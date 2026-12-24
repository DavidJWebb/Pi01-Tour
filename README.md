# A Tour of $\Pi^0_1$-Immunity

An AI-assisted Lean 4 formalization of David J. Webb’s *A Tour of $\Pi^0_1$-Immunity*. Seven of the eleven sections have proofs of all their numbered results. The remaining work is concentrated in the genericity constructions, the characterization of ω-c.e. sets, and five explicit literature inputs.

[Progress](#progress-by-section) · [Proof notes](#proof-notes) · [Deferred results](#deferred-results) · [Build and import](#build-and-import) · [Source files](#source-files) · [Dependencies](#dependencies-and-credits)

An infinite set is $\Pi^0_1$-immune if it has no infinite co-c.e. subset. Which Turing degrees contain such a set? When is the Dekker set $S(A)$ of finite prefixes of a real $A$ itself immune in this sense?

## Main results so far

**Computing and containing coincide (Theorem 4.1).** If $A$ computes a $\Pi^0_1$-immune set $B$, keep the prefixes of $A$ whose lengths belong to $B$. The resulting subset of $S(A)$ is immune and has degree exactly $\deg_T(A)$. The Lean theorem allows any oracle for the immunity condition.

**Robinson-dominance (Theorems 4.4 and 4.5).** For a computable approximation $a_s \to A$, let $m_a(n)$ be the least stage after which the first $n$ bits agree with $A$ forever. For $A \in \Delta^0_2$ the main equivalence is

$$
S(A) \text{ is } \Pi^0_1\text{-immune}
\quad\Longleftrightarrow\quad
\forall (a_s \to A)\ \forall g \text{ computable}\ \forall^\infty n,\quad g(n) < m_a(n).
$$

Here the outer quantifier ranges over **all computable approximations**, and the inequality must hold for all sufficiently large $n$. For a c.e. set, it suffices to use any one monotone enumeration.

**The degree version (Theorem 11.2).** A $\Delta^0_2$ real $A$ computes a $\Pi^0_1$-immune set exactly when there is a strictly increasing $h \leq_T A$ such that $m_a \circ h$ is dominant for **every** computable approximation $a$ to $A$. The same $h$ must work throughout. In [DegreeDominance.lean](Pi01Tour/DegreeDominance.lean) it bounds the use of a computation of the principal function of the immune set. The equivalence also holds outside $\Delta^0_2$, where Lemma 1.4 gives an immune prefix set and there are no computable approximations.

**Highness and DNC (Sections 5 and 7).** Every high degree and every diagonally noncomputable degree contains a $\Pi^0_1$-immune set. Among c.e. degrees the high ones are exactly those that do. The relative theorem in [CEDegrees.lean](Pi01Tour/CEDegrees.lean) says that if $Z \leq_T C$ and $C$ is c.e. in $Z$, then

$$
C \text{ computes a } \Pi^0_1(Z)\text{-immune set}
\quad\Longleftrightarrow\quad C' \equiv_T Z''.
$$

**Finite Ershov levels (Section 8).** For a real $A$, each of the following is equivalent to the others by [finite_ershov_equivalences](Pi01Tour/FiniteDegrees.lean).

1. $A$ bounds a high c.e. degree.
2. $A$ computes a $2$-c.e. $\Pi^0_1$-immune set.
3. $A$ computes an $n$-c.e. $\Pi^0_1$-immune set for some finite $n$.

**Lowness (Section 10).** The mixed lowness property says exactly that the oracle computes no $\Pi^0_1$-immune set. Ordinary lowness for $\Pi^0_1$-immunity says that it co-enumerates none, which is equivalent to computability. The latter equivalence uses the formalized September note.

## Progress by section

Numbering follows the manuscript with Theorem 11.5 on branching c.e. degrees. **Complete** means the listed results have proofs in this project or in a named import. **In progress** includes partially covered sections and results with deferred hypotheses. The proofs still **unwritten** outside the five deferred inputs are 6.6–6.7, 9.3 and 9.5. Open questions are outside the proof checklist.

| Section | Status | What is in Lean | Remaining work |
| --- | --- | --- | --- |
| 1. Introduction | Complete | The prefix witnesses in 1.2 and 1.4, Turetsky’s theorem 1.5, the proof of Conjecture 1.6 and the refutation of Conjecture 1.7. | — |
| 2. Cohesiveness | Complete | Lemma 2.3 relativized, Theorem 2.4 with recovery of the odd-indexed elements, and Corollary 2.5. | — |
| 3. Weak forms of cohesiveness | In progress | The degree implications for r- and q-cohesive sets, Theorem 3.5 conditional on 3.4, and unconditional Theorem 3.6. | Deferred 3.4. |
| 4. Dekker sets and Robinson-dominance | Complete | Theorems 4.1, 4.4 and 4.5, both c.e. representatives in 4.6, weak truth-table preservation in 4.8–4.9, and the Schnorr randomness results 4.11–4.12. | — |
| 5. Eventually different and DNC functions | Complete | High degrees (5.1), the bounded graph argument (5.3), both directions of the high-or-DNC equivalence (5.5) and the DNC corollary (5.6). | — |
| 6. High/low hierarchy | In progress | Theorem 6.3 and the transfer in 6.4 conditional on the named inputs below. The transfer covers consecutive positive jump levels and intermediate degrees. | Deferred inputs for 6.3–6.4 and direct 1-generic construction 6.6–6.7. |
| 7. C.e. degrees | Complete | Theorem 7.1 for c.e. degrees and its relative form, Corollary 7.2, and a counterexample to 1.7 with both oracles c.e. | — |
| 8. Finite Ershov levels | Complete | Major-subset criteria 8.2–8.3, highness 8.4 and the computable cut following it, the subset and introreducibility results 8.6–8.7, and all three implications of 8.8. | — |
| 9. Superlowness | In progress | Theorem 9.6 conditional on the Superlow Basis Theorem. The nonempty closed class of random reals is supplied explicitly. | The ω-c.e. characterization 9.3, superlow 1-generic construction 9.5 and deferred input for 9.6. |
| 10. Lowness | Complete | Both parts of 10.3, the minimal pair in 10.4, and 10.5 using the note’s addendum. | — |
| 11. The end of the Tour | In progress | The converse to Question 11.1, the degree characterization 11.2, and the branching and c.e. degree conclusions of 11.5. | The low conclusion of 11.5 uses the deferred Yates construction. |

## Proof notes

Several proofs take shorter routes than the manuscript. The section numbers refer to the statements.

- **Section 3.** If both the even- and odd-indexed elements of an r-cohesive set contained infinite co-c.e. subsets, a computable separator would split the original set. Induction on the cover extends the degree conclusion to any infinite subset of a finite union of r-cohesive sets. This includes the q-cohesive case.
- **Corollary 4.6.** Given a high c.e. set $C$, approximate a $C$-computable dominant function $d$ by $b_s$ with a $C$-computable modulus. Enumerate $\langle e,n\rangle$ if program $e$ on $n$ halts within some $b_s(n)$ steps. If the output is $y$, wait until a stage greater than $y$ to announce it. For each total program the true $d$ eventually exceeds its running time. Joining the new set with $C$ recovers the original degree, and 4.9 preserves immunity of the prefix set. For the other representative, use Dekker’s deficiency set. At each true stage $n$, its first $n$ bits have settled.
- **Theorem 5.1.** A high oracle computes a table in which every computable function eventually agrees with a fixed column. In row $n$, choose a value at most $n$ missing from the first $n$ columns. The resulting function is computably bounded and eventually different. Its graph gives the required immune set. This works relative to an oracle as well.
- **Theorems 7.1 and 11.2.** Both proofs approximate the principal function of the immune set. For a computable deadline $g$, the values that persist from stage $g(n)$ onward form a co-c.e. subset. The index of a value $x$ is at most $x$, so the existential search over indices is bounded. The reverse direction of 11.2 uses the fast approximation from 4.5.
- **[Conjecture 1.7](Pi01Tour/Separation.lean).** Fix any noncomputable low $A$. At least one member $B$ of a minimal pair of maximal sets fails to compute $A$. Every maximal set is high, so Corollary 7.2 rules out a $\Pi^0_1(B)$-immune set in $\Pi^0_1(A)$. Taking $A$ low simple gives two c.e. witnesses. The manuscript chooses different witnesses via the high/low hierarchy.
- **Theorem 8.4.** The infinite subset from 8.6 inherits immunity. Its c.e. oracle must be high by 7.1. Keeping track of the original c.e. layer in 8.6 also gives the computable cut in the observation after 8.4.

## Deferred results

There are no local `sorry` placeholders or new axioms. The following inputs are explicit parameters of the results that use them. Removing a parameter later requires a proof of the corresponding statement.

| Literature result | Lean input | Used by |
| --- | --- | --- |
| Lachlan’s major subset theorem | `MajorSubsetTheorem` | `exists_rCohesive` (3.5) |
| Downey–Miller jump inversion with a Martin-Löf random witness | `RandomJumpInversion` | `immune_same_jump` (6.3), `populate_immune` (6.4) |
| Jockusch–Shore population of the high/low hierarchy | `Populates (fun A ↦ REPred (· ∈ A))` | `populate_immune` (6.4) |
| Superlow Basis Theorem | `SuperlowBasis` | `superlow_random_immune` (9.6) |
| Yates’s relativized complete maximal set construction | `HasCompleteMaximal A` | `AllMaximalCE.low` and `low_branching_ce` (11.5) |

Lachlan’s minimal pair of maximal sets (10.4) is a separate result, already available in the imported note. The major-subset **criteria** in Section 8 hold without assuming the existence of major subsets.

## Build and import

The project uses Lean **4.36.0**. From the repository root with Elan installed, run

```sh
lake build
```

The first build fetches large upstream repositories. The committed [Lake manifest](lake-manifest.json) pins their revisions. For smaller targets, use `lake build Pi01Tour.DNC Pi01Tour.Separation` for Sections 5 and 7 or `lake build Pi01Tour.FiniteDegrees` for Section 8.

Import [Pi01Tour.lean](Pi01Tour.lean) for the whole project, or import individual modules. For example,

```lean
import Pi01Tour

open Pi01Tour

#check computesED_iff
#check ce_degree_iff_high
#check relative_ce_iff
#check separation_for_low
#check robinson_representatives
#check finite_ershov_equivalences
#check computesImmune_iff_degreeDominant
```

## Source files

The Tour includes infinitude in `ImmuneIn Z X`. Its second conjunct is the imported `IsPi01ImmuneIn Z X`, which also holds for finite sets. `Pi01Immune X` specializes the oracle to the empty set. Degree statements use representatives and Turing equivalence of their oracles.

| File | Contents |
| --- | --- |
| [Basic.lean](Pi01Tour/Basic.lean) | Immunity, degree predicates, the two initial prefix witnesses and the cohesive dichotomy. |
| [Cohesive.lean](Pi01Tour/Cohesive.lean) | Even-indexed subset construction and recovery from a co-c.e. superset. |
| [Major.lean](Pi01Tour/Major.lean) | Major subsets and the two-layer splitting argument. |
| [WeakCohesion.lean](Pi01Tour/WeakCohesion.lean) | The r-cohesive diagonalization and the q-cohesive join example. |
| [WeakDegrees.lean](Pi01Tour/WeakDegrees.lean) | The even/odd split and induction on finite covers by r-cohesive sets. |
| [Dekker.lean](Pi01Tour/Dekker.lean) | Prefix coding, bounded images under length, and degree preservation. |
| [Search.lean](Pi01Tour/Search.lean) | Computable selection from total c.e. relations. |
| [ComputableSeparation.lean](Pi01Tour/ComputableSeparation.lean) | Computable interpolation between a co-c.e. set and a c.e. superset. |
| [Relative.lean](Pi01Tour/Relative.lean) | Oracle computations, selection from c.e. relations, and reduction to the jump. |
| [Modulus.lean](Pi01Tour/Modulus.lean) | Approximations, the prefix modulus, and agreement with the enumeration definition. |
| [Robinson.lean](Pi01Tour/Robinson.lean) | The two directions of 4.5 and the reusable lemma `exists_fast_approx`. |
| [Simulation.lean](Pi01Tour/Simulation.lean) | Oracle uses, simulation on approximations and moduli for c.e. oracles. |
| [WeakTruthTable.lean](Pi01Tour/WeakTruthTable.lean) | Upward preservation of Robinson-dominance and prefix immunity. |
| [Enumerations.lean](Pi01Tour/Enumerations.lean) | Monotone approximations and Dekker’s deficiency set. |
| [Representatives.lean](Pi01Tour/Representatives.lean) | Delayed enumeration and the two c.e. representatives in a high c.e. degree. |
| [Randomness.lean](Pi01Tour/Randomness.lean) | Singleton Solovay tests, Schnorr randomness and the immune prefix set. |
| [Domination.lean](Pi01Tour/Domination.lean) | Low and high jump levels and Martin’s High Domination Theorem relative to an oracle. |
| [EventuallyDifferent.lean](Pi01Tour/EventuallyDifferent.lean) | Bounded eventually different functions, graph predictors and the high case. |
| [DNC.lean](Pi01Tour/DNC.lean) | Mathlib’s partial computable numbering, the fixed-point argument and the high-or-DNC equivalence. |
| [Hierarchy.lean](Pi01Tour/Hierarchy.lean) | Transfer of the first jump and higher jump inequalities. |
| [CEDegrees.lean](Pi01Tour/CEDegrees.lean) | Persistent values, the relative c.e. characterization, Turetsky’s theorem and 7.2. |
| [Separation.lean](Pi01Tour/Separation.lean) | Mixed lowness for c.e. degrees and the maximal-set counterexample to 1.7. |
| [Ershov.lean](Pi01Tour/Ershov.lean) | Nested c.e. differences, infinite subsets and introreducibility. |
| [FiniteDegrees.lean](Pi01Tour/FiniteDegrees.lean) | Highness at finite levels, computable cuts, two-change prefix sets and 8.8. |
| [Superlow.lean](Pi01Tour/Superlow.lean) | The complement of a universal test component and the basis argument. |
| [Lowness.lean](Pi01Tour/Lowness.lean) | Ordinary relative immunity and the two lowness characterizations. |
| [DegreeDominance.lean](Pi01Tour/DegreeDominance.lean) | A single increasing use bound for every approximation, and the converse via selected prefixes. |
| [Maximal.lean](Pi01Tour/Maximal.lean) | The separate branching and low conclusions of 11.5. |

## Dependencies and credits

| Repository | Use |
| --- | --- |
| [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2609.13297) | Direct Lake dependency, restricted to the package for Webb’s [*A Note on Lowness for Π⁰₁-Immunity*](https://arxiv.org/abs/2609.13297). Imports the note’s immunity predicates, dyadic prefix coding, maximal sets, and lowness proofs. |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86) | PaperLib v4.36.0. Arithmetical hierarchy, cohesive sets, Turing degrees, nested differences, Dekker deficiency sets, weak truth-table and truth-table reductions, and algorithmic randomness. |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/v4.36.0) | Oracle computability, the jump, totality, the low simple set, effective enumerations and convergence. |
| [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/v4.36.0) | Primitive recursion and partial computability including the fixed-point theorem, sets, order, filters, and the geometric series. |

The latter three libraries come through the note’s dependency graph. The [manifest](lake-manifest.json) lists the full transitive closure, including CSLib, CSLib Frontier and the supporting Lean tools. The Minimal Indices project is independent of this build.
