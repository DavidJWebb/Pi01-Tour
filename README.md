# A Tour of $\Pi^0_1$-Immunity

An AI-generated Lean 4 formalization of David J. Webb’s *A Tour of $\Pi^0_1$-Immunity*.

[Main results](#main-results) · [Section guide](#section-guide) · [Proof notes](#proof-notes) · [Build and import](#build-and-import) · [Source files](#source-files) · [Dependencies](#dependencies-and-credits)

An infinite set is $\Pi^0_1$-immune if it has no infinite co-c.e. subset. Which Turing degrees contain such a set? When is the Dekker set $S(A)$ of finite prefixes of a real $A$ itself immune in this sense?

## Main results

**Computing and containing coincide (Theorem 4.1).** If $A$ computes a $\Pi^0_1$-immune set $B$, keep the prefixes of $A$ whose lengths belong to $B$. The resulting subset of $S(A)$ is immune and has degree exactly $\deg_T(A)$. The Lean theorem allows any oracle for the immunity condition.

**Robinson-dominance (Theorems 4.4 and 4.5).** For a computable approximation $a_s \to A$, let $m_a(n)$ be the least stage after which the first $n$ bits agree with $A$ forever. For $A \in \Delta^0_2$ the main equivalence is

$$
S(A) \text{ is } \Pi^0_1\text{-immune}
\quad\Longleftrightarrow\quad
\forall (a_s \to A)\ \forall g \text{ computable}\ \forall^\infty n,\quad g(n) < m_a(n).
$$

Here the outer quantifier ranges over **all computable approximations**, and the inequality must hold for all sufficiently large $n$. For a c.e. set, it suffices to use any one monotone enumeration.

**The [use lemma](Pi01Tour/UseDominance.lean) (`piimdom`).** Suppose $\Phi^A=p_B$ computes the principal function of a $\Pi^0_1$-immune set $B$ with use bounded by $h$. Then $m_a\circ h$ is dominant for every computable approximation $a$ to $A$. The bound $h$ need not be computable or increasing.

**The degree version (Theorem 11.2).** A $\Delta^0_2$ real $A$ computes a $\Pi^0_1$-immune set exactly when there is a function $h\leq_T A$ such that $m_a\circ h$ is dominant for **every** computable approximation $a$ to $A$. The same $h$ must work throughout. [DegreeDominance.lean](Pi01Tour/DegreeDominance.lean) also recovers the original formulation with a strictly increasing witness. Every prefix modulus is nondecreasing, so one may replace $h(n)$ by $n+\max_{i\leq n}h(i)$. The equivalence extends outside $\Delta^0_2$, where Lemma 1.4 gives an immune prefix set and there are no computable approximations.

The [negative form of 11.2](Pi01Tour/Restrictions.lean) retains a useful intermediate inequality. The real $A$ computes no $\Pi^0_1$-immune set if and only if for **each** $h\leq_T A$ there are a computable approximation $a$ to $A$ and a computable function $g$ such that

$$
m_a(h(n))\leq h(n)\leq g(n) \quad\text{for infinitely many } n.
$$

Both $a$ and $g$ may depend on $h$. For unbounded $h$, apply the strictly increasing case at its successive record highs and take running maxima of the resulting deadlines. For bounded $h$, start the approximation after the relevant prefix has settled.

**Highness and DNC (Sections 5 and 7).** Every high degree and every diagonally noncomputable degree contains a $\Pi^0_1$-immune set. Among c.e. degrees the high ones are exactly those that do. The relative theorem in [CEDegrees.lean](Pi01Tour/CEDegrees.lean) says that if $Z \leq_T C$ and $C$ is c.e. in $Z$, then

$$
C \text{ computes a } \Pi^0_1(Z)\text{-immune set}
\quad\Longleftrightarrow\quad C' \equiv_T Z''.
$$

**The high/low hierarchy (Corollary 6.4).** Every proper level $H_{n+1}\setminus H_n$ and $L_{n+1}\setminus L_n$ contains a $\Delta^0_2$, $\Pi^0_1$-immune set. A [single further example](Pi01Tour/FirstLevels.lean) lies outside every $H_n$ and $L_n$.

**Finite Ershov levels (Section 8).** For a real $A$, each of the following is equivalent to the others by [finite_ershov_equivalences](Pi01Tour/FiniteDegrees.lean).

1. $A$ bounds a high c.e. degree.
2. $A$ computes a $2$-c.e. $\Pi^0_1$-immune set.
3. $A$ computes an $n$-c.e. $\Pi^0_1$-immune set for some finite $n$.

**Genericity and superlowness (Sections 6 and 9).** Every uniformly $\Delta^0_2$ family $\mathcal D$ admits a low $1$-generic real $A$ with no infinite member of $\mathcal D$ as a subset. For a uniformly co-c.e. family the same construction produces a superlow real. Taking the family of all co-c.e. sets gives a [superlow $1$-generic $\Pi^0_1$-immune set](Pi01Tour/SuperlowGeneric.lean). It is properly $\omega$-c.e. since a single constant bound on mind changes at all inputs would imply highness by Theorem 8.4.

**Lowness (Section 10).** The mixed lowness property says exactly that the oracle computes no $\Pi^0_1$-immune set. Ordinary lowness for $\Pi^0_1$-immunity says that it co-enumerates none, which is equivalent to computability. The latter equivalence uses the formalized September note.

## Section guide

The numbering follows the version of the manuscript that includes Theorem 11.5 on branching c.e. degrees. The table covers all eleven sections and omits the manuscript’s open questions.

The proofs of the numbered results appear here or in the listed dependencies. The local Lean files contain no proof placeholders or new axioms.

| Section | Formalized results |
| --- | --- |
| 1. Introduction | The prefix witnesses in 1.2 and 1.4, Turetsky’s theorem 1.5, the proof of Conjecture 1.6 and the refutation of Conjecture 1.7. |
| 2. Cohesiveness | Lemma 2.3 relativized, Theorem 2.4 with recovery of the odd-indexed elements, and Corollary 2.5. |
| 3. Weak forms of cohesiveness | The degree implications for r- and q-cohesive sets, [Lachlan’s Major Subset Theorem](https://github.com/DavidJWebb/Classical-Computability-Theory/blob/e3fd0c9cb37205cae297de57a7232f68665bf80e/ClassicalComputabilityTheory/Theorems/LachlanMajorSubset.lean) (3.4), and the [r- and q-cohesive counterexamples](Pi01Tour/WeakCohesion.lean) (3.5–3.6). |
| 4. Dekker sets and Robinson-dominance | Theorems 4.1, 4.4 and 4.5, the use lemma, both c.e. representatives in 4.6, weak truth-table preservation in 4.8–4.9, and the Schnorr randomness results 4.11–4.12. |
| 5. Eventually different and DNC functions | High degrees (5.1), the bounded graph argument (5.3), both directions of the high-or-DNC equivalence (5.5) and the DNC corollary (5.6). |
| 6. High/low hierarchy | [Theorem 6.3 and jump inversion for immune sets](Pi01Tour/Hierarchy.lean), [all proper levels and the intermediate case of Corollary 6.4](Pi01Tour/FirstLevels.lean), and the low $1$-generic construction (6.6–6.7). |
| 7. C.e. degrees | Theorem 7.1 and its relative form, Corollary 7.2, and two counterexamples to 1.7, one with two c.e. witnesses and one with the manuscript’s low generic and high₂ nonhigh c.e. witnesses. |
| 8. Finite Ershov levels | Major-subset criteria 8.2–8.3, highness 8.4 and the computable cut following it, the subset and introreducibility results 8.6–8.7, and all three implications of 8.8. |
| 9. Superlowness | The ω-c.e. characterization 9.3, downward closure of superlowness, the superlow generic construction 9.5, the Superlow Basis Theorem, the random degree in 9.6 and both properly ω-c.e. examples. |
| 10. Lowness | Both parts of 10.3, the minimal pair in 10.4, and 10.5 using the note’s addendum. The imported note also proves the exercise on classical immunity in §10. |
| 11. The end of the Tour | The five restrictions preceding Question 11.1, the converse to that question, both forms of 11.2 for arbitrary $h\leq_T A$, and the low, branching and c.e. degree conclusions of [Theorem 11.5](Pi01Tour/Maximal.lean). |

## Proof notes

Several proofs take different routes from the manuscript. The section numbers refer to the statements.

- **Section 3.** If both the even- and odd-indexed elements of an r-cohesive set contained infinite co-c.e. subsets, a computable separator would split the original set. Induction on the cover extends the degree conclusion to any infinite subset of a finite union of r-cohesive sets. This includes the q-cohesive case.
- **Theorems 4.5, 4.8, 7.1 and 11.2.** The [use lemma](Pi01Tour/UseDominance.lean) applies with $h(n)=n$ for the $n$th prefix of $A$ in 4.5, and with a computable bound for the corresponding weak truth-table reduction in 4.8. In 7.1 the c.e. oracle computes both a prefix settling bound and a use bound, so it computes their dominant composition. This argument relativizes. In 11.2 the use bound alone supplies the required witness. The converse uses the fast approximation from 4.5.
- **Corollary 4.6.** Given a high c.e. set $C$, approximate a $C$-computable dominant function $d$ by $b_s$ with a $C$-computable modulus. Enumerate $\langle e,n\rangle$ if program $e$ on $n$ halts within some $b_s(n)$ steps. If the output is $y$, wait until a stage greater than $y$ to announce it. For each total program the true $d$ eventually exceeds its running time. Joining the new set with $C$ recovers the original degree, and 4.9 preserves immunity of the prefix set. For the other representative, use Dekker’s deficiency set. At each true stage $n$, its first $n$ bits have settled.
- **Theorem 5.1.** A high oracle computes a table in which every computable function eventually agrees with a fixed column. In row $n$, choose a value at most $n$ missing from the first $n$ columns. The resulting function is computably bounded and eventually different. Its graph gives the required immune set. This works relative to an oracle as well.
- **Theorem 6.3.** Applying [Downey–Miller](https://github.com/DavidJWebb/Classical-Computability-Theory/blob/e3fd0c9cb37205cae297de57a7232f68665bf80e/ClassicalComputabilityTheory/Theorems/DowneyMillerJumpInversion.lean) and passing to the prefix set also gives `immune_jump_inversion`. For each $\Sigma^0_2$ set $S\geq_T\emptyset'$, some $\Delta^0_2$, $\Pi^0_1$-immune $B$ satisfies $B'\equiv_T S$.
- **Corollary 6.4.** [Jockusch and Shore (1983), Corollaries 3.3 and 3.4](https://doi.org/10.1090/S0002-9947-1983-0682720-1) give c.e. witnesses. Theorem 6.3 transfers the positive jump levels to immune sets. Jump monotonicity excludes level zero for the intermediate example. For $L_1\setminus L_0$, the low generic of 6.7 is noncomputable by immunity. For $H_1\setminus H_0$, choose a member of a minimal pair of maximal sets that fails to compute $\emptyset'$. Its degree has a $2$-c.e. immune representative by 4.6 and the prefix construction of Section 8.
- **Theorem 6.6.** Stage $e$ makes exactly $e+2$ attempts. Each rejected extension adds zeros that permanently satisfy at least one of the $e+1$ possible immunity requirements. An accepted extension adds a one and decides the $e$th c.e. set of strings. Later attempts preserve that decision. A zero at a position in $D_i$ records that its immunity requirement has been met. Genericity follows directly, and a computable index $j(e)$ identifies the requirement that decides whether $e\in A'$.
- **[Conjecture 1.7](Pi01Tour/Separation.lean).** Fix any noncomputable low $A$. At least one member $B$ of a minimal pair of maximal sets fails to compute $A$. Every maximal set is high, so Corollary 7.2 rules out a $\Pi^0_1(B)$-immune set in $\Pi^0_1(A)$. Taking $A$ low simple gives two c.e. witnesses. The [manuscript’s counterexample](Pi01Tour/FirstLevels.lean) takes a high₂ nonhigh c.e. set from the hierarchy theorem and the low $1$-generic from 6.7.
- **Theorem 8.4.** The infinite subset from 8.6 inherits immunity. Its c.e. oracle must be high by 7.1. Keeping track of the original c.e. layer in 8.6 also gives the computable cut in the observation after 8.4.
- **Theorem 9.3.** Start an approximation at zero and ask $\emptyset'$ whether the number of changes at $x$ ever exceeds each $k$ below the bound. The parity of the positive answers gives the final bit. Conversely, for a truth table over any c.e. oracle, each query answer changes at most once. PaperLib’s version of Nerode’s theorem gives the equivalent total-functional formulation of Definition 9.2.
- **Theorem 9.5.** For a fixed starting string the proposed extension changes at most once. For a fixed pair of strings each co-c.e. requirement contributes at most two changes to the rejection test. If an input changes at most $n$ times and the output for a fixed input changes at most $m$ times, the composite changes at most $n(m+1)+m$ times. Iterating this bound through stage $j(e)$ gives a computable bound for changes of the $e$th jump bit. Theorem 9.3 now gives superlowness. The manuscript’s separate polynomial count of adaptive oracle queries is not used or formalized here.
- **Theorem 9.6.** Apply the [Superlow Basis Theorem](https://github.com/DavidJWebb/Classical-Computability-Theory/blob/e3fd0c9cb37205cae297de57a7232f68665bf80e/ClassicalComputabilityTheory/Theorems/SuperlowBasis.lean) to the complement of a universal Martin-Löf test component of measure at most $1/2$. This gives a superlow Martin-Löf random $R$. Its prefix set $S(R)$ is Turing equivalent to $R$, superlow, $\Pi^0_1$-immune and properly $\omega$-c.e. The random real and the immune set are two representatives of the same degree.
- **Theorem 11.5.** The [relativized Yates theorem](https://github.com/DavidJWebb/Classical-Computability-Theory/blob/e3fd0c9cb37205cae297de57a7232f68665bf80e/ClassicalComputabilityTheory/Theorems/YatesCompleteMaximal.lean) gives an $A$-maximal set $M$ with $M\oplus A\equiv_T A'$. The prefix coding from the imported note gives an $A$-maximal set $N\equiv_T A'$. If every $A$-maximal set is c.e., then $N$ is c.e. and $A$ is low. The branching and c.e. degree conclusions use Lachlan’s relativized minimal pair of maximal sets.

## Build and import

The project uses Lean **4.36.0**. From the repository root with Elan installed, run

```sh
lake build
```

The first build fetches large upstream repositories. The committed [Lake manifest](lake-manifest.json) pins their revisions. For smaller targets, individual modules can be built separately.

```sh
lake build Pi01Tour.DNC Pi01Tour.Separation
lake build Pi01Tour.LowGeneric Pi01Tour.FirstLevels
lake build Pi01Tour.FiniteDegrees
lake build Pi01Tour.OmegaCE Pi01Tour.SuperlowGeneric
lake build ClassicalComputabilityTheory.Theorems.DowneyMillerJumpInversion
lake build ClassicalComputabilityTheory.Theorems.JockuschShoreHierarchy
lake build ClassicalComputabilityTheory.Theorems.JockuschShoreIntermediate
lake build ClassicalComputabilityTheory.Theorems.LachlanMajorSubset
lake build ClassicalComputabilityTheory.Theorems.SuperlowBasis
lake build ClassicalComputabilityTheory.Theorems.YatesCompleteMaximal
```

Import [Pi01Tour.lean](Pi01Tour.lean) for the whole project, or import individual modules. For example,

```lean
import Pi01Tour

open Pi01Tour

#check major_subset
#check exists_rCohesive
#check exists_qCohesive
#check piimdom
#check piimdom_relative
#check robinsonDominant_iff_immune_prefixSet
#check RobinsonDominant.of_wtt
#check computesED_iff
#check uniformDeltaTwo_iff
#check random_jump_inversion
#check immune_same_jump
#check immune_jump_inversion
#check low_generic_family
#check populate_ce
#check populate_immune
#check populate_all_immune
#check exists_separation_high_two
#check ce_degree_iff_high
#check relative_ce_iff
#check separation_for_low
#check robinson_representatives
#check finite_ershov_equivalences
#check omegaCE_iff_tt_jump
#check omegaCE_iff_total_functional
#check superlow_generic_proper
#check superlow_basis
#check superlow_random_immune
#check superlow_random_prefix
#check computesImmune_iff_degreeDominant
#check degreeDominant_iff_strictMono
#check fast_values_of_not_computesImmune
#check lowForMixed_iff_fast_values
#check lowForMixed_iff_fast_subsequences
#check exists_maximalIn_of_jump_degree
#check low_branching_ce
```

## Source files

The Tour includes infinitude in `ImmuneIn Z X`. Its second conjunct is the imported `IsPi01ImmuneIn Z X`, which also holds for finite sets. `Pi01Immune X` specializes the oracle to the empty set. Degree statements use representatives and Turing equivalence of their oracles.

| File | Contents |
| --- | --- |
| [Basic.lean](Pi01Tour/Basic.lean) | Immunity, degree predicates, the two initial prefix witnesses and the cohesive dichotomy. |
| [Cohesive.lean](Pi01Tour/Cohesive.lean) | Even-indexed subset construction and recovery from a co-c.e. superset. |
| [Major.lean](Pi01Tour/Major.lean) | The shared major subset definition, Lemma 3.4, the characterization in 8.2 and the two-layer splitting argument. |
| [WeakCohesion.lean](Pi01Tour/WeakCohesion.lean) | The r-cohesive diagonalization and the q-cohesive join example. |
| [WeakDegrees.lean](Pi01Tour/WeakDegrees.lean) | The even/odd split and induction on finite covers by r-cohesive sets. |
| [Dekker.lean](Pi01Tour/Dekker.lean) | Prefix coding, bounded images under length, and degree preservation. |
| [Search.lean](Pi01Tour/Search.lean) | Computable selection from total c.e. relations. |
| [ComputableSeparation.lean](Pi01Tour/ComputableSeparation.lean) | Computable interpolation between a co-c.e. set and a c.e. superset. |
| [Relative.lean](Pi01Tour/Relative.lean) | Oracle computations, selection from c.e. relations, and reduction to the jump. |
| [Modulus.lean](Pi01Tour/Modulus.lean) | Approximations, the prefix modulus, and agreement with the enumeration definition. |
| [Simulation.lean](Pi01Tour/Simulation.lean) | Oracle uses, simulation on approximations and moduli for c.e. oracles. |
| [UseDominance.lean](Pi01Tour/UseDominance.lean) | Persistent values and the use lemma, including its relative form. |
| [PrefixUse.lean](Pi01Tour/PrefixUse.lean) | Use bounds for computing the principal function of $S(A)$ from the bits of $A$. |
| [Robinson.lean](Pi01Tour/Robinson.lean) | The two directions of 4.5 and the reusable lemma `exists_fast_approx`. |
| [WeakTruthTable.lean](Pi01Tour/WeakTruthTable.lean) | Upward preservation of Robinson-dominance and prefix immunity. |
| [Enumerations.lean](Pi01Tour/Enumerations.lean) | Monotone approximations and Dekker’s deficiency set. |
| [Representatives.lean](Pi01Tour/Representatives.lean) | Delayed enumeration and the two c.e. representatives in a high c.e. degree. |
| [Randomness.lean](Pi01Tour/Randomness.lean) | Singleton Solovay tests, Schnorr randomness and the immune prefix set. |
| [Domination.lean](Pi01Tour/Domination.lean) | Low and high jump levels and Martin’s High Domination Theorem relative to an oracle. |
| [EventuallyDifferent.lean](Pi01Tour/EventuallyDifferent.lean) | Bounded eventually different functions, graph predictors and the high case. |
| [DNC.lean](Pi01Tour/DNC.lean) | Mathlib’s partial computable numbering, the fixed-point argument and the high-or-DNC equivalence. |
| [Hierarchy.lean](Pi01Tour/Hierarchy.lean) | Random and immune jump inversion, Theorem 6.3 and the Jockusch–Shore witnesses for the higher levels and intermediate degree in 6.4. |
| [Generic.lean](Pi01Tour/Generic.lean) | Meeting or avoiding c.e. sets of strings, finite jump computations and their uniform indices. |
| [Proposals.lean](Pi01Tour/Proposals.lean) | Search for a deciding extension and the one-change bound for each fixed input. |
| [ExtensionSteps.lean](Pi01Tour/ExtensionSteps.lean) | Active requirements, rejection by padding with zeros and the finite bound on attempts. |
| [GenericLimit.lean](Pi01Tour/GenericLimit.lean) | The limit real, infinitude, genericity, family immunity and reading its jump. |
| [EffectiveStages.lean](Pi01Tour/EffectiveStages.lean) | Computability of the approximations to the stages and jump bits. |
| [LowGeneric.lean](Pi01Tour/LowGeneric.lean) | Definition 6.5 with paired inputs, convergence, Theorem 6.6 and Corollary 6.7. |
| [FirstLevels.lean](Pi01Tour/FirstLevels.lean) | First proper levels, all of 6.4 and the high₂ counterexample after 7.2. |
| [CEDegrees.lean](Pi01Tour/CEDegrees.lean) | The relative c.e. characterization, Turetsky’s theorem and 7.2. |
| [Separation.lean](Pi01Tour/Separation.lean) | Mixed lowness for c.e. degrees and the maximal-set counterexample to 1.7. |
| [Ershov.lean](Pi01Tour/Ershov.lean) | Nested c.e. differences, infinite subsets and introreducibility. |
| [FiniteDegrees.lean](Pi01Tour/FiniteDegrees.lean) | Highness at finite levels, computable cuts, two-change prefix sets and 8.8. |
| [Changes.lean](Pi01Tour/Changes.lean) | Adding and composing bounds on mind changes, with conversions to PaperLib’s counter. |
| [OmegaCE.lean](Pi01Tour/OmegaCE.lean) | Both directions of 9.3 and the total-functional version via Nerode’s theorem. |
| [StageBounds.lean](Pi01Tour/StageBounds.lean) | A primitive recursive bound for changes of each stage and a computable bound for jump bits. |
| [Superlow.lean](Pi01Tour/Superlow.lean) | The specialization of the basis theorem to open sequences and the random degree in 9.6. |
| [SuperlowGeneric.lean](Pi01Tour/SuperlowGeneric.lean) | Downward closure, Theorem 9.5 for uniformly co-c.e. families and proper ω-c.e. examples. |
| [Lowness.lean](Pi01Tour/Lowness.lean) | Ordinary relative immunity and the two lowness characterizations. |
| [DegreeDominance.lean](Pi01Tour/DegreeDominance.lean) | Theorem 11.2, the equivalent strictly increasing form and the stronger negative result for arbitrary functions. |
| [Restrictions.lean](Pi01Tour/Restrictions.lean) | Downward closure of mixed lowness, the five restrictions before 11.1 and the negative version of 11.2. |
| [Maximal.lean](Pi01Tour/Maximal.lean) | An $A$-maximal representative of the jump degree and all three conclusions of 11.5. |

## Dependencies and credits

The Tour imports seven modules from the same pinned revision of Classical Computability Theory.

- [Major.lean](Pi01Tour/Major.lean) imports `ClassicalComputabilityTheory.Theorems.LachlanMajorSubset`. Theorem 3.5 uses the existence theorem. The criteria in Section 8 use only the definition `Set.IsMajorSubset`.
- [Hierarchy.lean](Pi01Tour/Hierarchy.lean) imports `ClassicalComputabilityTheory.Theorems.DowneyMillerJumpInversion` for 6.3, and [JockuschShoreHierarchy](https://github.com/DavidJWebb/Classical-Computability-Theory/blob/e3fd0c9cb37205cae297de57a7232f68665bf80e/ClassicalComputabilityTheory/Theorems/JockuschShoreHierarchy.lean) and [JockuschShoreIntermediate](https://github.com/DavidJWebb/Classical-Computability-Theory/blob/e3fd0c9cb37205cae297de57a7232f68665bf80e/ClassicalComputabilityTheory/Theorems/JockuschShoreIntermediate.lean) for 6.4. Both use [uniform pseudojump inversion](https://github.com/DavidJWebb/Classical-Computability-Theory/blob/e3fd0c9cb37205cae297de57a7232f68665bf80e/ClassicalComputabilityTheory/Theorems/JockuschShorePseudojump.lean).
- [Generic.lean](Pi01Tour/Generic.lean) imports `ClassicalComputabilityTheory.Prerequisites.Jump`.
- [Superlow.lean](Pi01Tour/Superlow.lean) imports `ClassicalComputabilityTheory.Theorems.SuperlowBasis` for Theorem 9.6. The generic example in 9.5 uses no basis theorem.
- [Maximal.lean](Pi01Tour/Maximal.lean) imports `ClassicalComputabilityTheory.Theorems.YatesCompleteMaximal` for Theorem 11.5.

| Repository | Use |
| --- | --- |
| [DavidJWebb/Classical-Computability-Theory](https://github.com/DavidJWebb/Classical-Computability-Theory/tree/e3fd0c9cb37205cae297de57a7232f68665bf80e) | Direct Lake dependency for major subsets, random jump inversion, the c.e. high and low hierarchies, finite jump computations, the Superlow Basis Theorem and Yates’s Complete Maximal Set Theorem. |
| [google-deepmind/formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/f9d1bd914e884d4f49573abc7aa3f2ba82fec413/arxiv/2609.13297) | Direct Lake dependency, restricted to the package for Webb’s [*A Note on Lowness for Π⁰₁-Immunity*](https://arxiv.org/abs/2609.13297). Imports the note’s immunity predicates, dyadic prefix coding, maximal sets, and lowness proofs. |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86) | PaperLib v4.36.0. Arithmetical hierarchy, cohesive sets, Turing degrees, nested differences, mind-change counts, Dekker deficiency sets, oracle substitution with use bounds, weak truth-table and truth-table reductions, Nerode’s theorem, and algorithmic randomness. |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/v4.36.0) | Oracle computability, finite simulations and their use bounds, the jump, totality, the low simple set, effective enumerations and convergence. |
| [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/v4.36.0) | Primitive recursion and partial computability including the fixed-point theorem, sets, order, filters, and the geometric series. |

The note and Classical Computability Theory use the same pinned versions of PaperLib, TauCeti and Mathlib. The [manifest](lake-manifest.json) lists the full transitive closure, including CSLib, CSLib Frontier and the supporting Lean tools. The Minimal Indices project is independent of this build.
