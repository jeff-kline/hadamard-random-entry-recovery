.PHONY: paper lean lean-v1.1
PDFLATEX ?= pdflatex
export SOURCE_DATE_EPOCH = 1797616800
export FORCE_SOURCE_DATE = 1
export TZ = UTC

paper:
	@mkdir -p build
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	cp build/main.pdf paper/main.pdf

# Lean 4 formalization: needs elan; downloads the Mathlib cache (several gigabytes).
lean:
	@mkdir -p build
	cd lean && bash scripts/check-config.sh && lake exe cache get && bash scripts/build.sh LocalCount
	cd lean && lake env lean LocalCountAudit.lean > ../build/lean-axioms.raw
	grep . build/lean-axioms.raw > build/lean-axioms.txt
	cmp build/lean-axioms.txt evidence/lean-axioms.txt && echo "MATCH: Lean axiom report equals evidence/lean-axioms.txt"

# v1.1: Theorem 1.2 with no hypotheses and its unconditional consequences. Also compiles the vendored
# copy of Blackthorn's Lean (lean/vendor/, several hundred files; the Mathlib cache does not cover it).
lean-v1.1:
	@mkdir -p build
	cd lean && bash scripts/check-config.sh && lake exe cache get && bash scripts/build.sh LocalCount.Integration.Unconditional
	cd lean && lake env lean LocalCount/Integration/Unconditional.lean > ../build/lean-axioms-v1.1.raw
	grep . build/lean-axioms-v1.1.raw > build/lean-axioms-v1.1.txt
	cmp build/lean-axioms-v1.1.txt evidence/lean-axioms-v1.1.txt && echo "MATCH: Lean axiom report equals evidence/lean-axioms-v1.1.txt"
