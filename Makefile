DRAT_DIR := external/drat-trim
LRAT_DIR := external/lrat-trim
BIN      := bin
CC       := gcc
CFLAGS   := -std=c99 -O2
LONG     := -DLONGTYPE

TOOLS := drat-trim lrat-check compress decompress gapless lrat-trim

all: $(addprefix $(BIN)/,$(TOOLS))

# These two are built without -DLONGTYPE, matching upstream
$(BIN)/drat-trim $(BIN)/gapless: $(BIN)/%: $(DRAT_DIR)/%.c | $(BIN)
	$(CC) $< $(CFLAGS) -o $@

# These three are built with -DLONGTYPE, matching upstream
$(BIN)/lrat-check $(BIN)/compress $(BIN)/decompress: $(BIN)/%: $(DRAT_DIR)/%.c | $(BIN)
	$(CC) $< $(CFLAGS) $(LONG) -o $@

# lrat-trim (checks and trims LRAT proofs), with the flags its ./configure uses
$(BIN)/lrat-trim: $(LRAT_DIR)/lrat-trim.c | $(BIN)
	$(CC) -Wall -O3 -DNDEBUG $< -o $@

$(BIN):
	mkdir -p $(BIN)

clean:
	rm -rf $(BIN)

.PHONY: all clean