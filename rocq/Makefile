# Build the Rocq port of BOBJ: check the theories, extract the interpreter
# to OCaml and compile it.
#
#   make          theories and _build/bobj
#   make web      _build/web, for browsers and Node
#   make test     a run inside Rocq, then the demos against the Java version
#   make clean

BUILD = _build
VFILES = $(filter %.v,$(shell cat _CoqProject))
# Extract.v is compiled separately: it writes the OCaml files.
THEORIES = $(filter-out theories/Extract.v,$(VFILES))

.PHONY: all theories web test clean

all: $(BUILD)/bobj

Makefile.rocq: _CoqProject
	rocq makefile -Q theories Bobj $(THEORIES) -o $@

theories: Makefile.rocq
	$(MAKE) -f Makefile.rocq

$(BUILD)/bobj_core.ml: $(THEORIES) theories/Extract.v Makefile.rocq
	$(MAKE) -f Makefile.rocq
	mkdir -p $(BUILD)
	cd $(BUILD) && rocq c -Q ../theories Bobj -o Extract.vo ../theories/Extract.v

$(BUILD)/bobj: $(BUILD)/bobj_core.ml bin/main.ml bin/host.ml
	cp bin/main.ml bin/host.ml $(BUILD)/
	cd $(BUILD) && ocamlfind ocamlopt -O3 -w -a -package zarith,unix -linkpkg \
	    bobj_core.mli bobj_core.ml host.ml main.ml -o bobj

web: $(BUILD)/bobj_core.ml
	web/build.sh

test: all $(BUILD)/Smoke.vo
	python3 tests/compare.py

$(BUILD)/Smoke.vo: tests/Smoke.v $(BUILD)/bobj_core.ml
	rocq c -Q theories Bobj -o $@ $<

clean:
	if [ -f Makefile.rocq ]; then $(MAKE) -f Makefile.rocq clean; fi
	rm -rf $(BUILD) Makefile.rocq Makefile.rocq.conf .Makefile.rocq.d
