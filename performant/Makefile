# Builds one `solve` executable in each logger folder (the benchmark's entry point).
#
#   make            optimized build
#   make checked    the same solvers with UBSan and no node pool, as solve-checked. Run them with
#                   tests/differential.py --checked, which adds macOS guard-page malloc.
#                   (AddressSanitizer hangs at startup on this toolchain, even on hello world.
#                   Where it works: make checked SANITIZE=address,undefined)
#   make test       build, then compare every solver with its Python prototype
#   make clean

CC      ?= cc
WARN    := -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Wshadow -Wstrict-prototypes
RELEASE := -O3 -DNDEBUG -flto $(WARN)
SANITIZE ?= undefined
CHECKED := -O1 -g -DCHECKED_ALLOC -fsanitize=$(SANITIZE) -fno-omit-frame-pointer -fno-sanitize-recover=all $(WARN)

NL := no-lookahead

BASE := $(NL)/dpll_cli.c $(NL)/formula.c $(NL)/proof_writer.c
UP   := $(NL)/propagate.c
TREE := $(NL)/proof_tree.c
HEADERS := $(wildcard $(NL)/*.h $(NL)/*/*.h)

# $(1) family, $(2) logger folder, $(3) the logger's shared sources
define LOGGER
$(NL)/$(1)/$(2)/solve: $(NL)/$(1)/$(2)/dpll.c $(NL)/$(1)/dpll_skeleton.c $(BASE) $(3) $(HEADERS)
	$$(CC) $$(RELEASE) -I$(NL) -I$(NL)/$(1) $(NL)/$(1)/$(2)/dpll.c $(NL)/$(1)/dpll_skeleton.c $(BASE) $(3) -lpthread -o $$@

$(NL)/$(1)/$(2)/solve-checked: $(NL)/$(1)/$(2)/dpll.c $(NL)/$(1)/dpll_skeleton.c $(BASE) $(3) $(HEADERS)
	$$(CC) $$(CHECKED) -I$(NL) -I$(NL)/$(1) $(NL)/$(1)/$(2)/dpll.c $(NL)/$(1)/dpll_skeleton.c $(BASE) $(3) -lpthread -o $$@

SOLVERS += $(NL)/$(1)/$(2)/solve
CHECKED_SOLVERS += $(NL)/$(1)/$(2)/solve-checked
endef

$(eval $(call LOGGER,no-up,dpll-logger-failed-paths-no-up,))
$(eval $(call LOGGER,no-up,dpll-logger-resolution-refutation-no-up,$(TREE)))
$(eval $(call LOGGER,up,dpll-logger-failed-paths-up,$(UP)))
$(eval $(call LOGGER,up,dpll-logger-resolution-refutation-up,$(UP) $(TREE) $(NL)/analyze.c))
$(eval $(call LOGGER,up-fld,dpll-logger-failed-paths-up-fld,$(UP)))
$(eval $(call LOGGER,up-fld,dpll-logger-resolution-refutation-up-fld,$(UP) $(TREE) $(NL)/analyze.c))
$(eval $(call LOGGER,up-fld,dpll-logger-resolution-refutation-up-fld-alt,$(UP) $(TREE) $(NL)/analyze.c))
$(eval $(call LOGGER,up-fld-hbr,dpll-logger-failed-paths-up-fld-hbr,$(UP)))
$(eval $(call LOGGER,up-fld-hbr,dpll-logger-resolution-refutation-up-fld-alt-hbr,$(UP) $(TREE) $(NL)/analyze.c))

all: $(SOLVERS)
checked: $(CHECKED_SOLVERS)
test: all
	python3 tests/differential.py
clean:
	rm -f $(SOLVERS) $(CHECKED_SOLVERS)
	rm -rf $(addsuffix .dSYM,$(CHECKED_SOLVERS))

.DEFAULT_GOAL := all
.PHONY: all checked test clean
