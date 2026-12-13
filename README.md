# Rainbow bases and related problems

Yan-cheng Lin · [ORCID](https://orcid.org/0009-0000-8474-1268) · Drafts of 13–14 December 2026

This collection studies exact rainbow decompositions, their obstructions, and related questions about matroid intersection. The last paper concerns invariant spaces on paths. The general form of Rota's basis conjecture remains open in this work.

These are private working manuscripts. The [Lean companion](lean/README.md) proves the main statements of 01, 03, 04, 06, 09, 10 and 11 in the models described there. Paper 02 uses the published dense triangle decomposition theorem as an explicit input. Paper 08 has verified finite reductions and certificate checkers. Papers 05 and 07 have partial proofs. See the [declarations](lean/RotaSeries/Audit.lean) and [reference audit](lean/audit.json).

| Paper | Manuscript | Source | Pages |
|---|---|---|---:|
| 01 | [The lattice of rainbow bases in a matroid and a polynomial bound for repeated decompositions](papers/01/main.pdf) | [TeX](papers/01/main.tex) | 4 |
| 02 | [Rota's basis conjecture with a linear bound on the excess of parallel classes](papers/02/main.pdf) | [TeX](papers/02/main.tex) | 4 |
| 03 | [Common colourings of two matroids when one is paving](papers/03/main.pdf) | [TeX](papers/03/main.tex) | 4 |
| 04 | [Rainbow decompositions of disjoint bases in split matroids and repeated bases in paving matroids](papers/04/main.pdf) | [TeX](papers/04/main.tex) | 10 |
| 05 | [Rainbow Spanning Trees from Hamilton Paths of Bounded Edge Multiplicity](papers/05/main.pdf) | [TeX](papers/05/main.tex) | 16 |
| 06 | [Rota's basis conjecture for three repeated bases](papers/06/main.pdf) | [TeX](papers/06/main.tex) | 5 |
| 07 | [Prescribed Columns and Sparse Completion for Random Matroid Bases](papers/07/main.pdf) | [TeX](papers/07/main.tex) | 9 |
| 08 | [Completing Two Rows or Two Columns of a Rainbow Tree Array](papers/08/main.pdf) | [TeX](papers/08/main.tex) | 6 |
| 09 | [Graphic counterexamples to Chow's rectangular basis conjecture up to width n−2](papers/09/main.pdf) | [TeX](papers/09/main.tex) | 3 |
| 10 | [When Removable Bases Form a Matroid](papers/10/main.pdf) | [TeX](papers/10/main.tex) | 5 |
| 11 | [Synchrony and Antisynchrony on a Path](papers/11/main.pdf) | [TeX](papers/11/main.tex) | 4 |

A [short alternative for paper 04](papers/04/short/main.pdf) covers the first theorem alone. The main manuscript is the recommended version.

## Paths and random bases

[Paper 05](papers/05/main.pdf) counts ordinary rainbow tree arrays for paths of bounded edge multiplicity. Its last example has many solutions, yet almost every cell misses the original edge set prescribed for its column. [Paper 07](papers/07/main.pdf) asks when one can keep those prescriptions, even under sparse partial assignments. The exchange method of 02 supplies sampling laws for arbitrary matroids. The two papers use related changes of measure to retain exact marginals.

## Reading and reproducing the examples

Each paper is self-contained. Run \`tectonic main.tex\` in its directory, or compile twice with a recent LaTeX distribution. The bibliography is included in the source. The [finite checks](checks/) use Python and illustrate selected steps. They are independent of the PDF build.

The version and author information for this collection are in [CITATION.cff](CITATION.cff). For a specific paper, cite its own title and the corresponding version.
