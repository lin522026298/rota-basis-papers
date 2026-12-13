# Lean proofs for Rainbow bases and related problems

Six papers have a Lean proof of their main mathematical statements in this snapshot. For the other five, the table identifies the last proved step. The general Rota basis conjecture remains open in this collection. The checked statements can be read in the source independently of the papers.

## Reproduce the checks

Use Git, Python 3.10 or later, and Lean via elan. From this directory run

```sh
lake exe cache get
python verify.py --report local-report.json
```

The toolchain is Lean 4.36.0-rc2. The Lake manifest pins mathlib to `07977d2921637684e9ecdf70fc1927570233637d` and fixes the other dependencies. Keep the manifest when cloning. The first run needs access to the pinned dependencies. You can also run `lake build RotaSeries.Audit` to see the full compiler output.

[Audit.lean](RotaSeries/Audit.lean) lists the declarations checked with `#print axioms`. The verifier requires every listed declaration to have a report, rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`, and records SHA-256 digests of the sources after normalizing line endings. [The reference report](audit.json) records this snapshot. A count of declarations measures neither the length nor the mathematical importance of a proof. Equivalence with the prose still requires reading the definitions and hypotheses.

## Main statements covered

| Paper | Entry point | Scope |
| --- | --- | --- |
| [01](../papers/01/main.pdf) | [RainbowMatroid.thm_lattice and thm_k](RotaSeries/P01.lean) | Disjoint labelled bases of a positive-rank finite matroid. The integral lattice is characterized in both directions, including saturation. For every integer k ≥ 2n⁵ there are kn rainbow bases with each label used k times. |
| [03](../papers/03/main.pdf) | [thm_main](RotaSeries/P03.lean) and [example_m_eq_two_sharp](RotaSeries/P03/Sharp.lean) | Equitable common independent partitions for m ≥ 3 with one paving matroid. An explicit six-element instance shows the obstruction at m = 2. |
| [04](../papers/04/main.pdf) | [disjoint_split_bases](RotaSeries/P04/Ground.lean) and [repeated_rows](RotaSeries/P04/RowBases.lean) | Arbitrary m ≥ r. The split theorem uses the component characterization in the paper and permits unused elements. The second theorem permits overlapping or repeated bases when the simplification or its dual is paving. The code minimizes excess for the first theorem. The quantitative move count in Proposition 2.1 is proved separately in the paper. |
| [06](../papers/06/main.pdf) | [permute_rows and rota_three](RotaSeries/P06.lean) | Any positive rank, at most three row types up to parallelism, arbitrary multiplicities and overlapping rows. The output supplies a permutation of each original row. [Rank three](RotaSeries/P06/RankThree.lean) is proved directly. |
| [09](../papers/09/main.pdf) | [thm_chow](RotaSeries/P09.lean) | Graphic counterexamples for all n ≥ 4 and 2 ≤ b ≤ n − 2 in the finite multigraph model. Separate declarations cover the two exceptional trees and the prescribed columns. |
| [10](../papers/10/main.pdf) | [criterion, test_iff and balance](RotaSeries/P10.lean) | All finite matroids, arbitrary labelled repetitions, the two-copy test and simultaneous laminar balance. The formal definition of a flacet uses connected minors. See the proof guide below. |
| [11](../papers/11/main.pdf) | [thm_classification](RotaSeries/P11/Classify.lean) and [count_invariant_subspaces](RotaSeries/P11.lean) | Positive path length and a nonzero finite-dimensional real normed space. Includes the reduction from invariant linear spaces, uniqueness, counting and [spectral inclusion](RotaSeries/P11/Spectral.lean). |

## Reductions with a separate input or complexity argument

**[Paper 02](../papers/02/main.pdf).** The two conclusions [thm_main and thm_freq](RotaSeries/P02.lean) take [Tripartite.BKLOT](RotaSeries/P02/Tripartite.lean) as an explicit hypothesis. It states the three-part case of [Barber, Kühn, Lo, Osthus and Taylor, Theorem 1.2(i)](https://arxiv.org/abs/1603.01043). We apply it with ε = 1/50. Reserve selection, weighted balancing, avoidance in permutations, the equalization of the parts and restoration of all labels have Lean proofs. The proof of the external theorem remains in the literature. Hypotheses belong to a theorem's type, so the axiom report alone does not show this distinction.

**[Paper 08](../papers/08/main.pdf).** [Rows.two_rows](RotaSeries/P08/RowInstance.lean) and [Columns.Padded.two_columns](RotaSeries/P08/ColumnInstance.lean) establish both finite reductions on graph inputs, with the additional promises of the two theorems. The [certificate module](RotaSeries/P08/Certificates.lean) supplies Boolean checks for completion, one-hot certificate lengths and counts of the finite query sets. [The two combined declarations](RotaSeries/P08.lean) link satisfiability and acceptance. The paper gives the polynomial-time algorithms. Parsing, machine-level running times and the general complexity-class inference are outside Lean.

## Partial proofs

| Paper | Checked statements | Work still required for the main theorem |
| --- | --- | --- |
| [05](../papers/05/main.pdf) | [Rainbow selection and convex decomposition](RotaSeries/P05.lean) and [finite upper and lower switching bounds](RotaSeries/P05/Matching.lean) for edge marginals in a uniform perfect matching. | The conditional perturbation estimate, spectral and probabilistic bounds, reserve construction and final assembly for paths and trees. |
| [07](../papers/07/main.pdf) | [Tree marginals and singleton obstruction](RotaSeries/P07.lean). [Design](RotaSeries/P07/Design.lean) proves equivalence with triangle decompositions and the signed integer lattice condition. | Concentration for volume sampling, the existence of a nonnegative decomposition, the asymptotic probability bounds and the random complete-graph obstruction. Signed solutions alone can have negative entries. |

## Proof guide for paper 10

A flacet in a component is encoded as a nonempty proper flat whose restriction and contraction are connected. This is the connected-minor characterization used in the manuscript. The geometric equivalence with being a facet of the base polytope is outside the Lean development.

[Slack.lean](RotaSeries/P10/Slack.lean) gives a direct argument for the rank presentation. For a set A, sum the slack r(A) − |B ∩ A| over all bases B. In a connected matroid this sum is positive for every nonempty proper A. If a set of the prescribed size fails to be a basis, choose a violated inequality of least total slack. A separation of either minor splits the inequality into two smaller ones. At least one still fails, and the two positive totals add up to the original total. This contradicts minimality.

[Global.lean](RotaSeries/P10/Global.lean) assembles the component presentations. [Labels.lean](RotaSeries/P10/Labels.lean) handles repeated elements. The [quota](RotaSeries/P10/Quotas.lean) and [balance](RotaSeries/P10/Balance.lean) arguments give the forward direction. For the converse, [Minors.lean](RotaSeries/P10/Minors.lean) supplies common completions. Two tags separate their shared elements in [Criterion.lean](RotaSeries/P10/Criterion.lean), producing the width-two obstruction.

## Provenance

The accompanying code was developed with Gemini 4 Neon and OpenAI Codex. The working papers and the Lean statements are separate artifacts. This snapshot records the machine checks of the listed Lean statements.
