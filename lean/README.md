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
| [06](../papers/06/main.pdf) | [permute_rows and rota_three](RotaSeries/P06.lean) | Any positive rank, at most three row types up to parallelism, arbitrary multiplicities and overlapping rows. The output supplies a permutation of each original row. [Rank three](RotaSeries/P06/RankThree.lean) is proved directly. |
| [09](../papers/09/main.pdf) | [thm_chow](RotaSeries/P09.lean) | Graphic counterexamples for all n ≥ 4 and 2 ≤ b ≤ n − 2 in the finite multigraph model. Separate declarations cover the two exceptional trees and the prescribed columns. |
| [10](../papers/10/main.pdf) | [criterion, test_iff and balance](RotaSeries/P10.lean) | All finite matroids, arbitrary labelled repetitions, the two-copy test and simultaneous laminar balance. The formal definition of a flacet uses connected minors. See the proof guide below. |
| [11](../papers/11/main.pdf) | [thm_classification](RotaSeries/P11/Classify.lean) and [count_invariant_subspaces](RotaSeries/P11.lean) | Positive path length and a nonzero finite-dimensional real normed space. Includes the reduction from invariant linear spaces, uniqueness, counting and [spectral inclusion](RotaSeries/P11/Spectral.lean). |

## Partial proofs

| Paper | Checked statements | Work still required for the main theorem |
| --- | --- | --- |
| [02](../papers/02/main.pdf) | [Reserve and placement](RotaSeries/P02.lean), including weighted balance, a permutation local lemma and collision-free placement of the low-frequency symbols under either numerical hypothesis. [Residual.lean](RotaSeries/P02/Residual.lean) verifies local balance and a 0.99n minimum degree bound before equalizing the parts. | Equalize the three parts, prove the required dense graph decomposition theorem, and lift the full array back to the original parallel classes. |
| [04](../papers/04/main.pdf) | [Intersection and blocker bounds, disjoint paving case](RotaSeries/P04.lean) and [parallel simplification for a fixed layout](RotaSeries/P04/Parallel.lean). | Complete the switching argument for split matroids and the existence proof for repeated paving and dual-paving inputs. |
| [05](../papers/05/main.pdf) | [Rainbow selection and convex decomposition](RotaSeries/P05.lean) and [finite upper and lower switching bounds](RotaSeries/P05/Matching.lean) for edge marginals in a uniform perfect matching. | The conditional perturbation estimate, spectral and probabilistic bounds, reserve construction and final assembly for paths and trees. |
| [07](../papers/07/main.pdf) | [Tree marginals and singleton obstruction](RotaSeries/P07.lean). [Design](RotaSeries/P07/Design.lean) proves equivalence with triangle decompositions and the signed integer lattice condition. | Concentration for volume sampling, the existence of a nonnegative decomposition, the asymptotic probability bounds and the random complete-graph obstruction. Signed solutions alone can have negative entries. |
| [08](../papers/08/main.pdf) | [Rows.reduction and Columns.reduction](RotaSeries/P08.lean), including the defect witnesses, and [deterministic placement without frozen columns](RotaSeries/P08/Padded.lean). | Link all auxiliary graph and array constructions, account for the input size and running time, and prove membership and hardness in the complexity model. The two NP-completeness theorems remain open in this formalization. |

## Proof guide for paper 10

A flacet in a component is encoded as a nonempty proper flat whose restriction and contraction are connected. This is the connected-minor characterization used in the manuscript. The geometric equivalence with being a facet of the base polytope is outside the Lean development.

[Slack.lean](RotaSeries/P10/Slack.lean) gives a direct argument for the rank presentation. For a set A, sum the slack r(A) − |B ∩ A| over all bases B. In a connected matroid this sum is positive for every nonempty proper A. If a set of the prescribed size fails to be a basis, choose a violated inequality of least total slack. A separation of either minor splits the inequality into two smaller ones. At least one still fails, and the two positive totals add up to the original total. This contradicts minimality.

[Global.lean](RotaSeries/P10/Global.lean) assembles the component presentations. [Labels.lean](RotaSeries/P10/Labels.lean) handles repeated elements. The [quota](RotaSeries/P10/Quotas.lean) and [balance](RotaSeries/P10/Balance.lean) arguments give the forward direction. For the converse, [Minors.lean](RotaSeries/P10/Minors.lean) supplies common completions. Two tags separate their shared elements in [Criterion.lean](RotaSeries/P10/Criterion.lean), producing the width-two obstruction.

## Provenance

The accompanying code was developed with Gemini 4 Neon and OpenAI Codex. The working papers and the Lean statements are separate artifacts. This snapshot records the machine checks of the listed Lean statements.
