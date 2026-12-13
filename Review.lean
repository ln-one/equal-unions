import EqualUnions

/-!
# Reading the proof

Open this file in Lean. Each command shows the type of a declaration.
Follow its name to the definition or proof. The numbers below refer to
Equal Unions with Prescribed Group Sizes.
-/

open EqualUnions

/-! ## The five statements -/

#check Paper.equal_unions
#check Paper.one_success
#check Paper.all_successes
#check Paper.code_length
#check Paper.rates

/-! ## Theorem 1

Check the model before looking at the bounds. A collision is an ordered
list of blocks. The condition on the flattened list enforces disjointness,
even when two labels carry identical columns.
-/

#check Resolve.Avoids
#check possible
#check Transmission.Optimal
#check scale
#check prescribed
#check of_merged
#check Paper.merging

/-! ### Why can the search continue?

At a stalled node every label is unlikely. Double counting gives room
for padding. A bound on total loss then supplies enough small covers.
-/

#check Static.staticBound
#check fullDiscardBound
#print Repair.SmallCover
#check Repair.collision_at_stuck_node
#check Repair.pool_budget
#check Repair.prescribed_collision
#check Repair.exists_small_loss
#check Repair.repair
#check Repair.pad
#check Resolve.progress
#check Search.search

/-! ### What pays for a witness?

Read the word, recover the answer and replay the trace. Check that a
positive answer occupies exactly one of the two fields. The convolution
sums over all possible splits between them.
-/

#check Replay.readWord_correct
#check Replay.readAnswer_correct
#check Replay.message_injective
#check Replay.payload_size
#check Upper.length_split
#check Counting.replay_bound
#check Counting.cancellation

/-! ### Why does the choice of survivors not matter?

Choose the population before choosing a target. On a good target the
cost bound holds simultaneously for every possible set of survivors.
-/

#check Population.find_population
#check Population.rare
#check Lower.good_supply
#check Eligible.light_bill
#check Eligible.witness_budget
#check Headers.count_for_growth

/-! ### Where do the estimates meet? -/

#check Lower.encoding
#check Growth.growth
#check Dense.dense
#check Construction.upper

/-! ## Corollaries 2 and 3

The first successful slot gives a useful row. The last successful
slot ends the schedule. The two costs can differ even at n = k.
-/

#check Transmission.One
#check Transmission.Exact
#check Transmission.All
#check Transmission.Exact.one
#check Transmission.single
#check Transmission.clearing

/-! ## Corollaries 4 and 5

Check which groups are compared, then where distinctness enters.
The file Analysis/AuditRates.lean continues with the real rate statements.
-/

#check Disjoint.Superimposed
#check Disjoint.prescribed_pair
#check Disjoint.optimal
#check Thin.Family
#check Disjoint.capacity
#check Thin.capacity
#check Paper.Exponential
