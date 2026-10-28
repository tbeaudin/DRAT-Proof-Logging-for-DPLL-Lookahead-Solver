DRAT_DIR := external/drat-trim
BIN      := bin
CC       := gcc
CFLAGS   := -std=c99 -O2
LONG     := -DLONGTYPE

TOOLS := drat-trim lrat-check compress decompress gapless

all: $(addprefix $(BIN)/,$(TOOLS))

# These two are built without -DLONGTYPE, matching upstream
$(BIN)/drat-trim $(BIN)/gapless: $(BIN)/%: $(DRAT_DIR)/%.c | $(BIN)
	$(CC) $< $(CFLAGS) -o $@

# These three are built with -DLONGTYPE, matching upstream
$(BIN)/lrat-check $(BIN)/compress $(BIN)/decompress: $(BIN)/%: $(DRAT_DIR)/%.c | $(BIN)
	$(CC) $< $(CFLAGS) $(LONG) -o $@

$(BIN):
	mkdir -p $(BIN)

clean:
	rm -rf $(BIN)

.PHONY: all clean