# Private Forecasts across Independent Markets

LaTeX source for the paper, rebuilt from the December 2 research draft.

## Build

```bash
latexmk -pdf main.tex
```

This runs pdflatex and bibtex (Econometrica style, `ecta.bst`) and needs a standard TeX Live install.

## Layout

- `main.tex`: preamble, title page, abstract
- `sections/`: one file per section and appendix
- `references.bib`: bibliography. Each entry was checked against its Crossref/publisher record, or against arXiv, zbMATH or RePEc where those were incomplete. The exception is the companion Lean repository.
- `code/replication_cost_lp.py`: exact LP computations behind Table 1 and Appendix B (standard-library Python)

## Before circulating

- Add the author line: `\author{}` in `main.tex` is empty, as in the draft.
- Set `\PaperLeanLocation` in `main.tex` to the location of the paper-specific Lean package (Appendix C).
- Appendix C repeats the draft's description of what that package checks. It has not been checked against the package.

## Replication

```bash
python3 code/replication_cost_lp.py
```

This reproduces the five-cycle distance, R_1 to R_3, the five-cycle R_1, and both one-market directions. Run `python3 code/replication_cost_lp.py 4` for R_4, which takes about two minutes.
