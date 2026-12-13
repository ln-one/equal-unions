import EqualUnions.Tail
import EqualUnions.Moments

/-!
# Short descriptions for every surviving set

This file combines the two tail estimates and verifies the arithmetic
conditions for the header and the omitted heavy rows on a real run.
-/
namespace EqualUnions.Eligible
open EqualUnions.Population EqualUnions.Upper EqualUnions.Moments EqualUnions.Headers
open EqualUnions.Tail EqualUnions.Counting
open Classical
noncomputable section
variable {X R State : Type}

theorem restrict_two (xs : List X) (p q : X → Bool) :
    xs.length ≤ (xs.filter p).length + (xs.filter q).length +
      (xs.filter (fun x => !(p x) && !(q x))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases a : p x <;> cases b : q x <;>
      simp only [List.filter_cons, a, b, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, if_true, if_false,
        List.length_cons] <;> omega

theorem select_support (V : List X) (nd : V.Nodup) (Y : List X)
    (sub : Y.Sublist V) : (selected V (carrier Y)).length = Y.length := by
  apply Nat.le_antisymm
  · apply Static.subsetLength (nd.filter _)
    exact fun _ h => (selected_mem.mp h).2
  · apply Static.subsetLength (nd.sublist sub)
    exact fun _ h => selected_mem.mpr ⟨sub.subset h, h⟩

variable (H : Replay.Table R X) (rows : List R) (M t : Nat) (V : List X)

def light (r : R) : Prop := weight H M t V r < M
def unknown (B : Replay.Target X) := rows.filter (fun r =>
  missed H B r && !(decide (light H M t V r)))

theorem unknown_cost {B : Replay.Target X} (ok : ¬heavy H rows M t V B) :
    (unknown H rows M t V B).length * M ≤ 80*rows.length := by
  let U := rows.filter (missed H B)
  let p := fun r => !(decide (light H M t V r))
  have eq : U.filter p = unknown H rows M t V B := by
    unfold U p unknown
    rw [List.filter_filter]
    apply congrArg (fun f => List.filter f rows)
    funext r
    exact Bool.and_comm _ _
  rw [← eq, ← total_const (U.filter p), total_filter]
  apply Nat.le_trans _ (Nat.le_of_not_gt ok)
  apply total_mono
  intro r _
  split
  · rename_i yes
    have ge : ¬ light H M t V r := by simpa [p] using yes
    exact Nat.le_of_not_gt ge
  · exact Nat.zero_le _

/-- There are at most q missed heavy rows, of total weight at most
80q. A mark costs at most M + 2 bits above the binomial factor. -/
theorem witness_budget (n k : Nat) (big : V.length ≤ n) (kpos : 0 < k)
    (kn : k ≤ n) (tk : t ≤ k) (cap : M = level n k)
    {B : Replay.Target X} (ok : ¬heavy H rows M t V B) :
    ∃ rs : List R, (∀ r, r ∈ rows → ¬light H M t V r → ¬Replay.word H B r → r ∈ rs) ∧
      ∀ z, z ≤ rs.length → z ≤ t / 2 → allowed V.length k (2^(82*rows.length)) z := by
  let D := unknown H rows M t V B
  refine ⟨D, ?_, ?_⟩
  · intro r mem high miss
    have off : ¬hits H B r := miss
    simp [D, unknown, missed, off, high, mem]
  intro z few small
  have price : D.length*M ≤ 80*rows.length := unknown_cost H rows M t V ok
  have len : D.length ≤ rows.length := List.length_filter_le _ _
  have bits : (M+2)*z ≤ 82*rows.length := by
    have hz := Nat.mul_le_mul_right M few
    rw [Nat.add_mul, Nat.mul_comm M]
    omega
  have width : V.length ≤ 2^(M+1)*k := by
    rw [cap]
    exact Nat.le_trans big (Nat.le_of_lt (level_bounds kpos kn).2)
  have twice : 2*V.length ≤ 2^(M+2)*k := by
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ width
  refine ⟨by omega, ?_⟩
  calc
    (2*V.length)^z ≤ (2^(M+2)*k)^z := Nat.pow_le_pow_left twice _
    _ = 2^((M+2)*z)*k^z := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bits)

variable {tr : Replay.Trace X} {B : Replay.Target X}
variable {C : Replay.Controller X R State} {s : State}

theorem survivor_good (Y : List X) (nd : V.Nodup) (sub : Y.Sublist V) (size : Y.length = t)
    (run : Replay.Run H C s (carrier Y) tr B) (finish : (Replay.deleted tr).length = t/2)
    (ok : bad (heavy H rows M t V) (t-t/2) Y = false) :
    ¬heavy H rows M t V B := by
  have dom : ∀ x, carrier Y x → x ∈ V := fun _ h => sub.subset h
  have safe : ∀ x, B x → x ∈ Y := fun x hx => (run.recover x).mpr (Or.inl hx)
  have eq : carrier (selected V B) = B := by
    funext x
    apply propext
    exact ⟨fun hx => (selected_mem.mp hx).2,
      fun hx => selected_mem.mpr ⟨sub.subset (safe x hx), hx⟩⟩
  have num := survivor_count nd dom run
  rw [select_support V nd Y sub, size, finish] at num
  have part : selected V B ⊆ Y := fun x hx => safe x (selected_mem.mp hx).2
  have good := good_subset (nd.sublist sub) (nd.filter _) part
    (show (selected V B).length = t-t/2 by omega) ok
  unfold selected at eq
  rw [eq] at good
  exact good

theorem charge_count (Y : List X) (yn : Y.Nodup) (run : Replay.Run H C s (carrier Y) tr B)
    (r : R) :
    depth ((Replay.encode H (light H M t V) B tr).counts r) ≤
      (if missed H B r then weight H M t V r else 0) + excess H M t V r Y := by
  by_cases hl : light H M t V r ∧ ¬Replay.word H B r
  · obtain ⟨D, nd, mem, eq⟩ := Replay.initial_count (light H M t V) run hl.1 hl.2
    have inc : D ⊆ Y.filter (H r) := fun x h => List.mem_filter.mpr ((mem x).mp h)
    have rev : Y.filter (H r) ⊆ D := fun x h => (mem x).mpr (List.mem_filter.mp h)
    have same : D.length = count (H r) Y :=
      Nat.le_antisymm (Static.subsetLength nd inc) (Static.subsetLength (yn.filter _) rev)
    have lost : missed H B r = true := decide_eq_true hl.2
    have lw : weight H M t V r < M := hl.1
    rw [← eq, same, if_pos lost]
    simp only [excess, if_pos lw]
    omega
  · simp [Replay.encode, hl, depth]

theorem light_bill (Y : List X) (yn : Y.Nodup) (run : Replay.Run H C s (carrier Y) tr B)
    (ok : ¬heavy H rows M t V B) (small : costly H rows M t V Y = false) :
    depthSum rows (Replay.encode H (light H M t V) B tr).counts ≤ 88*rows.length := by
  have totalBound : depthSum rows (Replay.encode H (light H M t V) B tr).counts ≤
      total rows (fun r => (if missed H B r then weight H M t V r else 0)
        + excess H M t V r Y) :=
    total_mono (fun r _ => charge_count H M t V Y yn run r)
  rw [total_add, ← total_filter] at totalBound
  have few : extra H rows M t V Y ≤ 8*rows.length :=
    Nat.le_of_not_gt (of_decide_eq_false small)
  unfold heavy at ok
  unfold extra at few
  omega

end
end EqualUnions.Eligible
