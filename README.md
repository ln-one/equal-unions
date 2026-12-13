# Equal Unions with Prescribed Group Sizes

Chunran Zhang · Southwest Jiaotong University · [ORCID](https://orcid.org/0009-0005-8865-2090)

How small can the ground set of $n$ labelled sets be if no $m$ disjoint
groups of prescribed sizes have the same union?

Write $k$ for the sum of the sizes and $u$ for the smallest. For $n \ge 2k$,
the minimum is $\Theta(u\log_2(n/k))$, uniformly in $m$. In particular,
[merging all but a smallest group](EqualUnions/Paper.lean#L38) changes
the minimum by at most an absolute factor.

## Read the proof

[Paper.lean](EqualUnions/Paper.lean) states the results in paper order.
Open [Review.lean](Review.lean) in Lean to inspect the intermediate
statements and jump to their proofs.

| Result | Statement | Proof |
| --- | --- | --- |
| Theorem 1 · Prescribed sizes | [equal_unions](EqualUnions/Paper.lean#L25) | [Main](EqualUnions/Main.lean#L128) |
| Corollary 2 · First success | [one_success](EqualUnions/Paper.lean#L61) | [Transmission](EqualUnions/Transmission.lean) |
| Corollary 3 · Complete schedule | [all_successes](EqualUnions/Paper.lean#L73) | [Transmission](EqualUnions/Transmission.lean) |
| Corollary 4 · Disjointly superimposed codes | [code_length](EqualUnions/Paper.lean#L89) | [Disjoint](EqualUnions/Disjoint.lean) |
| Corollary 5 · Rates | [finite powers](EqualUnions/Paper.lean#L104) and [limit superior](Analysis/Rates.lean#L64) | [Codes](EqualUnions/Capacity.lean) and [thin families](EqualUnions/ThinCapacity.lean) |

The [model](EqualUnions/Dense.lean) allows two labels to carry the same
column. Flattening the list of groups must give a list without duplicates.
Thus no label can occur twice, even in different groups.

For the key counting step, start at [message_injective](EqualUnions/Replay.lean#L352).
A label recorded as the last witness of a disappearing row also gives
away a positive answer. With $a$ deletions and $z$ marked labels, the
encoder sends only $a-z$ positive positions. Their two counts add to $a$,
which gives [equation (1)](EqualUnions/Counting.lean#L164) by Vandermonde's identity.

## Reproduce the checks

With [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0)
and Lake, run the following in the repository root.

~~~sh
sh check.sh
~~~

This builds the finite proofs using only the Lean standard library,
checks the reading guide and audits the axioms. It includes the two
integer power bounds of Corollary 5 at every sufficiently large height.

Only the passage to logarithms and the limit superior uses mathlib.
To check the entire development, pass the root of a built
[mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/v4.24.0)
checkout. From a fresh clone the following commands fetch just the
required cache entries and their dependencies.

~~~sh
git clone --depth 1 --branch v4.24.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
(cd ../mathlib4 && lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Deriv \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity)
sh check.sh ../mathlib4
~~~

[Audit.lean](Audit.lean) and [AuditRates.lean](Analysis/AuditRates.lean)
check every theorem declaration in the imported project modules,
including private lemmas. They reject new axioms and any theorem
depending on axioms other than `propext`, `Classical.choice` and
`Quot.sound`. Both builds treat warnings as errors.

## Follow the constants

For all $n \ge k$, put

$$
D=\left\lceil\frac{n-k+1}{m-1}\right\rceil,\qquad
S=\min\{D,u(1+\lfloor\log_2(n/k)\rfloor)\}.
$$

The [finite theorem](EqualUnions/Main.lean#L128) gives $S\le 2185Q$
and $Q\le 24S$ for the minimum height $Q$. If $D\le u+1$, then $Q=D$.

1. [Discard](EqualUnions/Discard.lean) proves the finite form of
   Lindström's theorem and bounds all discards along a search path.
   [Repair](EqualUnions/Repair.lean) turns a stalled search into a
   collision. These give the progress condition in [Search](EqualUnions/Search.lean).
2. [Population](EqualUnions/Population.lean) restricts the labels
   before the search. [Eligible](EqualUnions/Eligible.lean) bounds
   the encoding cost for every possible surviving half.
3. [Headers](EqualUnions/Headers.lean#L314) charges at most 177 bits
   per row for counts and 82 for witnesses beyond the binomial factor.
   Two more bits cover the two restrictions to half the targets.
4. [Lower](EqualUnions/Lower.lean) combines the estimates.
   [Growth](EqualUnions/Growth.lean) converts the count to a power
   bound with exponent $8(261+12)q=2184q$.
   [Construction](EqualUnions/Construction.lean) gives the upper bound.
