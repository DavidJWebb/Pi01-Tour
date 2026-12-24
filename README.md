# A Tour of $\Pi^0_1$-Immunity

An AI-assisted Lean 4 formalization of David J. Webb’s *A Tour of $\Pi^0_1$-Immunity*. The project is in progress.

[Progress](#progress-by-section) · [Deferred results](#deferred-results) · [Build and import](#build-and-import) · [Source files](#source-files) · [Dependencies](#dependencies-and-credits)

An infinite set is $\Pi^0_1$-immune if it has no infinite co-c.e. subset. Which Turing degrees contain such a set? When is the Dekker set $S(A)$ of finite prefixes of a real $A$ itself immune in this sense?

## Main results so far

**Computing and containing coincide (Theorem 4.1).** If $A$ computes a $\Pi^0_1$-immune set $B$, keep the prefixes of $A$ whose lengths belong to $B$. The resulting subset of $S(A)$ is immune and has degree exactly $\deg_T(A)$. The Lean theorem allows any oracle for the immunity condition.

**Robinson-dominance (Theorems 4.4 and 4.5).** For a computable approximation $a_s \to A$, let $m_a(n)$ be the least stage after which the first $n$ bits agree with $A$ forever. For $A \in \Delta^0_2$ the main equivalence is

$$
S(A) \text{ is } \Pi^0_1\text{-immune}
\quad\Longleftrightarrow\quad
\forall (a_s \to A)\ \forall g \text{ computable}\ \forall^\infty n,\quad g(n) < m_a(n).
$$

Here the outer quantifier ranges over **all computable approximations**, and the inequality must hold for all sufficiently large $n$. For a c.e. set, it suffices to use any one monotone enumeration. The formal proof of 4.5 constructs an approximation directly from an infinite co-c.e. set of true prefixes. For each bit it searches for a value consistent with every surviving candidate up to a computable bound. The resulting approximation settles by stage $n$ at every length $n$ represented in that set.

**Lowness (Section 10).** The mixed lowness property says exactly that the oracle computes no $\Pi^0_1$-immune set. Ordinary lowness for $\Pi^0_1$-immunity says that it co-enumerates none, which is equivalent to computability. The latter equivalence uses the formalized September note.

## Progress by section

Numbering follows the manuscript with Theorem 11.5 on branching c.e. degrees. **Complete** means the listed results have proofs in this project or in a named import. **In progress** includes partially covered sections and results with deferred hypotheses. **Unwritten** means no proof of the section’s main results is present yet. Open questions are outside the proof checklist.

| Section | Status | What is in Lean | Remaining work |
| --- | --- | --- | --- |
| 1. Introduction | In progress | Ordinary immunity and the prefix witnesses in 1.2 and 1.4. Conjecture 1.6 follows from §10. | Turetsky’s theorem 1.5 via §7 and the counterexample to Conjecture 1.7. |
| 2. Cohesiveness | Complete | Lemma 2.3 relativized, Theorem 2.4 with recovery of the odd-indexed elements, and Corollary 2.5. | — |
| 3. Weak forms of cohesiveness | In progress | Definitions 3.1–3.3, Theorem 3.5 conditional on 3.4, and unconditional Theorem 3.6. | Deferred 3.4 and the background degree implications for r- and q-cohesiveness. |
| 4. Dekker sets and Robinson-dominance | In progress | Theorems 4.1, 4.4, 4.5, Lemma 4.11 and Corollary 4.12. The randomness argument uses total Solovay tests. | Robinson’s representative result for 4.6 and preservation under weak truth-table reductions in 4.8–4.9. |
| 5. Eventually different and DNC functions | Unwritten | — | High degrees, eventually different functions and the DNC consequence. |
| 6. High/low hierarchy | In progress | Theorem 6.3 and the transfer in 6.4 conditional on the named inputs below. The transfer covers consecutive positive jump levels and intermediate degrees. | Direct 1-generic construction 6.6–6.7. |
| 7. C.e. degrees | Unwritten | — | The highness characterization 7.1, its relative form, and the separation in 7.2. |
| 8. Finite Ershov levels | In progress | Major-subset criteria 8.2–8.3, Lemma 8.6 and the introreducible degree result 8.7. | Highness 8.4 and the equivalences in 8.8. |
| 9. Superlowness | In progress | Theorem 9.6 conditional on the Superlow Basis Theorem. The nonempty closed class of random reals is supplied explicitly. | The ω-c.e. characterization 9.3 and superlow 1-generic construction 9.5. |
| 10. Lowness | Complete | Both parts of 10.3, the minimal pair in 10.4, and 10.5 using the note’s addendum. | — |
| 11. The end of the Tour | In progress | The branching and c.e. degree conclusions in 11.5 are unconditional. Lowness uses Yates. The fast approximation lemma for 11.2 is in §4. | The degree characterization 11.2 and the remaining dependencies of 11.5. |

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

The first build fetches large upstream repositories. The committed [Lake manifest](lake-manifest.json) pins their revisions. For a smaller target that omits the measure-theoretic randomness files, use `lake build Pi01Tour.Robinson`.

Import [Pi01Tour.lean](Pi01Tour.lean) for the whole project, or import individual modules. For example,

```lean
import Pi01Tour.Robinson

open Pi01Tour

#check ComputesImmuneIn.exists_subset_prefixSet
#check robinsonDominant_iff_enumeration
#check robinsonDominant_iff_immune_prefixSet
```

## Source files

The Tour includes infinitude in `ImmuneIn Z X`. Its second conjunct is the imported `IsPi01ImmuneIn Z X`, which also holds for finite sets. `Pi01Immune X` specializes the oracle to the empty set. Degree statements use representatives and Turing equivalence of their oracles.

| File | Contents |
| --- | --- |
| [Basic.lean](Pi01Tour/Basic.lean) | Immunity, degree predicates, the two initial prefix witnesses and the cohesive dichotomy. |
| [Cohesive.lean](Pi01Tour/Cohesive.lean) | Even-indexed subset construction and recovery from a co-c.e. superset. |
| [Major.lean](Pi01Tour/Major.lean) | Major subsets and the two-layer splitting argument. |
| [WeakCohesion.lean](Pi01Tour/WeakCohesion.lean) | The r-cohesive diagonalization and the q-cohesive join example. |
| [Dekker.lean](Pi01Tour/Dekker.lean) | Prefix coding, bounded images under length, and degree preservation. |
| [Search.lean](Pi01Tour/Search.lean) | Computable selection from total c.e. relations. |
| [Modulus.lean](Pi01Tour/Modulus.lean) | Approximations, the prefix modulus, and agreement with the enumeration definition. |
| [Robinson.lean](Pi01Tour/Robinson.lean) | The two directions of 4.5 and the reusable lemma `exists_fast_approx`. |
| [Randomness.lean](Pi01Tour/Randomness.lean) | Singleton Solovay tests, Schnorr randomness and the immune prefix set. |
| [Hierarchy.lean](Pi01Tour/Hierarchy.lean) | Transfer of the first jump and higher jump inequalities. |
| [Ershov.lean](Pi01Tour/Ershov.lean) | Nested c.e. differences, infinite subsets and introreducibility. |
| [Superlow.lean](Pi01Tour/Superlow.lean) | The complement of a universal test component and the basis argument. |
| [Lowness.lean](Pi01Tour/Lowness.lean) | Ordinary relative immunity and the two lowness characterizations. |
| [Maximal.lean](Pi01Tour/Maximal.lean) | The separate branching and low conclusions of 11.5. |

## Dependencies and credits

| Repository | Use |
| --- | --- |
| [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2609.13297) | Direct Lake dependency, restricted to the package for Webb’s [*A Note on Lowness for Π⁰₁-Immunity*](https://arxiv.org/abs/2609.13297). Imports the note’s immunity predicates, dyadic prefix coding, maximal sets, and lowness proofs. |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86) | PaperLib v4.36.0. Arithmetical hierarchy, cohesive sets, Turing degrees, nested differences, truth-table reductions, and algorithmic randomness. |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/v4.36.0) | Oracle computability, the jump, effective enumerations and convergence. |
| [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/v4.36.0) | Primitive recursion and partial computability, sets, order, filters, and the geometric series. |

The latter three libraries come through the note’s dependency graph. The [manifest](lake-manifest.json) lists the full transitive closure, including CSLib, CSLib Frontier and the supporting Lean tools. The Minimal Indices project is independent of this build.
