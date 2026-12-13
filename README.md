# Rota’s basis conjecture and related problems

**Yan-cheng Lin** · [ORCID](https://orcid.org/0009-0000-8474-1268) · Preprints, 13–14 December 2026

[Read the collected volume (72-page PDF)](https://zenodo.org/records/25160497/files/00_Rota_Basis_Collection.pdf) · [Zenodo v1.0](https://doi.org/10.5281/zenodo.25160497) · [All versions](https://doi.org/10.5281/zenodo.25160496)

Write *n* bases of a rank-*n* matroid as the rows of a square. Can we permute each row so that every column is a basis? Rota’s conjecture asks for this in full generality. These papers treat special cases, count solutions and study what happens when some entries or entire column sets are prescribed.

## Suggested reading order

Start with [random bases and sparse completion](papers/07/main.pdf). For arbitrary finite matroids, [the rainbow basis lattice](papers/01/main.pdf) gives a decomposition after sufficiently many copies. For a single copy, [the parallel class bound](papers/02/main.pdf) gives an exact result when the number of classes is close to the rank.

The first column gives the reading order. The paper numbers are stable identifiers for the manuscripts and Lean files.

| Order | Paper | Manuscript (PDF) | Pages | Sources |
|---:|:---:|---|---:|---|
| 1 | 07 | [Prescribed Columns and Sparse Completion for Random Matroid Bases](papers/07/main.pdf) | 9 | [TeX](papers/07/main.tex) · [Lean](lean/RotaSeries/P07/Companion.lean) |
| 2 | 01 | [The lattice of rainbow bases in a matroid and a polynomial bound for repeated decompositions](papers/01/main.pdf) | 4 | [TeX](papers/01/main.tex) · [Lean](lean/RotaSeries/P01.lean) |
| 3 | 02 | [Rota's basis conjecture with a linear bound on the excess of parallel classes](papers/02/main.pdf) | 4 | [TeX](papers/02/main.tex) · [Lean](lean/RotaSeries/P02.lean) |
| 4 | 05 | [Rainbow Spanning Trees from Hamilton Paths of Bounded Edge Multiplicity](papers/05/main.pdf) | 16 | [TeX](papers/05/main.tex) · [Lean](lean/RotaSeries/P05/Companion.lean) |
| 5 | 03 | [Common colourings of two matroids when one is paving](papers/03/main.pdf) | 4 | [TeX](papers/03/main.tex) · [Lean](lean/RotaSeries/P03.lean) |
| 6 | 04 | [Rainbow decompositions of disjoint bases in split matroids and repeated bases in paving matroids](papers/04/main.pdf) | 10 | [TeX](papers/04/main.tex) · [Lean](lean/RotaSeries/P04.lean) |
| 7 | 06 | [Rota's basis conjecture for three repeated bases](papers/06/main.pdf) | 5 | [TeX](papers/06/main.tex) · [Lean](lean/RotaSeries/P06.lean) |
| 8 | 08 | [Completing Two Rows or Two Columns of a Rainbow Tree Array](papers/08/main.pdf) | 6 | [TeX](papers/08/main.tex) · [Lean](lean/RotaSeries/P08.lean) |
| 9 | 09 | [Graphic counterexamples to Chow's rectangular basis conjecture up to width n−2](papers/09/main.pdf) | 3 | [TeX](papers/09/main.tex) · [Lean](lean/RotaSeries/P09.lean) |
| 10 | 10 | [When Removable Bases Form a Matroid](papers/10/main.pdf) | 5 | [TeX](papers/10/main.tex) · [Lean](lean/RotaSeries/P10.lean) |
| 11 | 11 | [Synchrony and Antisynchrony on a Path](papers/11/main.pdf) | 4 | [TeX](papers/11/main.tex) · [Lean](lean/RotaSeries/P11.lean) |

Paper 11 concerns invariant spaces on paths. The [short version of paper 04](papers/04/short/main.pdf) covers only its first theorem.

## Two ways to arrange a family of trees

[Paper 05](papers/05/main.pdf) counts rainbow spanning tree decompositions of Hamilton paths of bounded edge multiplicity. Some families have many such decompositions even though almost every cell misses its prescribed column set. [Paper 07](papers/07/main.pdf) gives conditions under which every column can recover its prescribed set and every sufficiently sparse legal partial filling extends to a solution.

## Proofs and reproducibility

The [Lean guide](lean/README.md) states the hypotheses and scope of each formalization. The main results of 01, 03, 04, 06, 09, 10 and 11 are checked in the models described there. Paper 02 takes a published triangle decomposition theorem as an explicit hypothesis. Paper 08 checks the finite reductions and certificates, with the running-time argument in the manuscript. Papers 05 and 07 have partial Lean proofs. The general conjecture remains open in this collection.

- [Audited declarations](lean/RotaSeries/Audit.lean) · [Dependency report and source hashes](lean/audit.json) · [Finite examples](checks/README.md)
- To build a manuscript, run `tectonic main.tex` in its directory. Each source includes its bibliography.
- To cite an individual paper, give its title and paper number with the [collection DOI](https://doi.org/10.5281/zenodo.25160497). The DOI identifies the whole volume. [Citation metadata](CITATION.cff)
