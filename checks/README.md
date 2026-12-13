# Finite examples

Run `python checks/examples.py` with Python 3.10 or later from the repository root. The script uses only the standard library. Run with assertions enabled.

* **01.** One four-row assignment in the Vámos matroid gives 126 rainbow bases. In each colour every nontrivial cut admits an exchange across it.
* **02.** Rational arithmetic checks the inequalities for the two mean weights, the permutation local lemma and the final cross-part degree.
* **03.** On the Fano plane with two free elements added at rank three, the script tries every partition into three classes of size three for the second matroid. It also checks the opposite-edge example in the two-colour case.
* **09.** For every rank from 4 through 50 and every indicated width, the program checks the two ordinary partitions and enumerates the eight possible triples of quotient edge types.

These tests illustrate the arguments on finite inputs. The manuscripts contain the general proofs.

Two separate checks can be run with `python checks/paper04.py` for the earlier rank-four selection argument (superseded by the uniform three-column argument in Section 6.3) and `python checks/paper06.py` for the arithmetic of the multiplicity reduction through rank 300.

For 05 and 07 run `python checks/papers05_07.py`. This checks the disjoint paths and their prescription counts for ranks 2 through 100, all 8,000 triples of 3-subsets of a 6-set against exact minimum misses, the associated factorial moments, joint inclusion inequalities on a partition matroid, and an explicit reweighting on binary products. These finite examples do not establish the large-order thresholds.
