/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# NP membership for uniform multipurpose machines with unit jobs and chains

The verifier checks a Boolean table recording which jobs reach which others by nonempty
paths. It rejects cycles and tests uniqueness of immediate predecessors and successors
in the resulting order, so redundant arcs are allowed. It also checks a schedule in integer
ticks. For a well-formed instance with a feasible schedule, taking the product of the speed
numerators as the number of ticks per time unit makes every unit job's duration integral in
ticks. Rounding both ends of each interval down to ticks then preserves its duration and
every required separation.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan

open MetaMathlibExt BitstringEncoding
open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed)
open MultipurposeParallelTwoMachinesUnitChainsMakespan (IsChains)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)

private abbrev Input := MultipurposeUniformMachinesUnitChainsMakespanInstance
private abbrev JobData := List (ℕ × List ℕ)
private abbrev Network := List (ℕ × ℕ)
private abbrev Table := List (List Bool)

/-! ### Checking the precedence order -/

private def graphCheck (n : ℕ) (E : Network) (T : Table) : Bool :=
  let jobs := List.range n
  let R (j k : ℕ) := (T.getD j []).getD k false = true
  let next (j k : ℕ) := R j k ∧ ∀ c ∈ jobs, ¬(R j c ∧ R c k)
  decide ((∀ e ∈ E, e.1 < n ∧ e.2 < n) ∧ (∀ j ∈ jobs, ¬R j j) ∧
    (∀ j ∈ jobs, ∀ k ∈ jobs, R j k ↔ (j, k) ∈ E ∨ ∃ c ∈ jobs, R j c ∧ (c, k) ∈ E) ∧
    (∀ j ∈ jobs, ∀ a ∈ jobs, ∀ b ∈ jobs, next j a → next j b → a = b) ∧
    (∀ j ∈ jobs, ∀ a ∈ jobs, ∀ b ∈ jobs, next a j → next b j → a = b))

private def graphSpec (n : ℕ) (E : Network) (R : Fin n → Fin n → Prop) : Prop :=
  let next (j k : Fin n) := R j k ∧ ∀ c, ¬(R j c ∧ R c k)
  (∀ e ∈ E, e.1 < n ∧ e.2 < n) ∧ (∀ j, ¬R j j) ∧
    (∀ j k, R j k ↔ Prec E j k ∨ ∃ c, R j c ∧ Prec E c k) ∧
    (∀ j a b, next j a → next j b → a = b) ∧
    (∀ j a b, next a j → next b j → a = b)

private theorem graphCheck_iff (n : ℕ) (E : Network) (T : Table) :
    graphCheck n E T = true ↔ graphSpec n E (fun j k => (T.getD j []).getD k false = true) := by
  simp only [graphCheck, decide_eq_true_eq, graphSpec, Fin.forall_iff, Fin.exists_iff,
    exists_prop, List.mem_range, Prec, Fin.mk.injEq]

-- The last-arc equation forces every nonempty path into the table. Once the diagonal
-- is empty, acyclicity lets us run the equation backwards to rule out spurious entries.
private theorem graph_sound {i : Input} {T : Table}
    (h : graphCheck i.1.1.2.1.length i.1.2 T = true) :
    PrecWellFormed i.1.1.2.1.length i.1.2 ∧ IsChains i.1 := by
  let n := i.1.1.2.1.length
  let R (j k : Fin n) := (T.getD j []).getD k false = true
  have spec : graphSpec n i.1.2 R := (graphCheck_iff _ _ _).mp h
  obtain ⟨bounds, diag, step, chains⟩ := spec
  have forward (j k : Fin n) (p : Relation.TransGen (Prec i.1.2) j k) : R j k := by
    induction p with
    | single e => exact (step _ _).mpr (.inl e)
    | tail _ e ih => exact (step _ _).mpr (.inr ⟨_, ih, e⟩)
  have acyclic (j : Fin n) := fun p => diag j (forward j j p)
  have : Std.Irrefl (Relation.TransGen (Prec (n := n) i.1.2)) := ⟨acyclic⟩
  have eq : R = Relation.TransGen (Prec i.1.2) := by
    funext j k
    refine propext ⟨?_, forward j k⟩
    induction k using (Finite.wellFounded_of_trans_of_irrefl
        (Relation.TransGen (Prec (n := n) i.1.2))).induction with
    | h k ih =>
      intro hk
      rcases (step j k).mp hk with e | ⟨c, hc, e⟩
      · exact .single e
      · exact (ih c (.single e) hc).tail e
  rw [eq] at chains
  exact ⟨⟨bounds, acyclic⟩, chains⟩

private theorem graph_complete {i : Input} (hw : WellFormed i) :
    ∃ T, graphCheck i.1.1.2.1.length i.1.2 T = true ∧
      (bitEncode T).length ≤ i.1.1.2.1.length * (2 * (i.1.1.2.1.length * 3) + 1) := by
  classical
  let n := i.1.1.2.1.length
  let R := Relation.TransGen (Prec (n := n) i.1.2)
  let T := List.ofFn fun j : Fin n => List.ofFn fun k : Fin n => decide (R j k)
  refine ⟨T, (graphCheck_iff _ _ _).mpr ?_, ?_⟩
  · have eq : (fun j k : Fin n => (T.getD j []).getD k false = true) = R := by
      funext j k
      unfold T
      rw [List.getD_eq_getElem _ [] (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn,
        List.getD_eq_getElem _ false (by rw [List.length_ofFn]; exact k.isLt), List.getElem_ofFn,
        decide_eq_true_eq]
    rw [eq]
    exact ⟨hw.1.2.2.2.1, hw.1.2.2.2.2, Relation.transGen_iff _, hw.2.1⟩
  · refine (PolyRaw.length_encode_list_le T (n * 3) ?_).trans_eq (by rw [List.length_ofFn])
    intro row hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (PolyRaw.length_encode_list_le _ 1 (fun _ _ => le_rfl)).trans_eq
      (by rw [List.length_ofFn])

/-! ### A covering list of labelled intervals

Each row gives the zero-based job and machine indices and the start and finish ticks.
Closure under successor ensures coverage, even if an untrusted list duplicates a job.
The checks apply to every pair of rows, so we may select any row for each job.
-/

private abbrev Interval := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Sheet := List Interval

private def fits (m k : ℕ) (J : JobData) : Prop :=
  J.length = 1 ∧ ∀ o ∈ J, o.1 = 1 ∧ k + 1 ∈ o.2 ∧ ∀ v ∈ o.2, 0 < v ∧ v ≤ m

private def timed (D K : ℕ) (s z : ℕ × ℕ) : Prop :=
  z.1 * s.1 + D * s.2 ≤ z.2 * s.1 ∧ z.2 ≤ K * D

private def valid (i : Input) (D : ℕ) (r : Interval) : Prop :=
  r.1.1 < i.1.1.2.1.length ∧ r.1.2 < i.2.length ∧
    fits i.1.1.1 r.1.2 (i.1.1.2.1.getD r.1.1 []) ∧
    timed D i.1.1.2.2 (i.2.getD r.1.2 (1, 1)) r.2

private def compatible (E : Network) (r q : Interval) : Prop :=
  (r.1.1 = q.1.1 ∨ r.1.2 ≠ q.1.2 ∨ r.2.2 ≤ q.2.1 ∨ q.2.2 ≤ r.2.1) ∧
    ((r.1.1, q.1.1) ∈ E → r.2.2 ≤ q.2.1)

private def covered (n : ℕ) (L : Sheet) (j : ℕ) : Prop :=
  j = n ∨ ∃ r ∈ L, r.1.1 = j

private def checks (i : Input) (D : ℕ) (L : Sheet) : Prop :=
  0 < D ∧ 0 < i.1.1.1 ∧ i.1.1.1 = i.2.length ∧
    (∀ s ∈ i.2, 0 < s.1 ∧ 0 < s.2) ∧ covered i.1.1.2.1.length L 0 ∧
    ∀ r ∈ L, valid i D r ∧ covered i.1.1.2.1.length L (r.1.1 + 1) ∧
      ∀ q ∈ L, compatible i.1.2 r q

private theorem ticks_sound {s z : ℕ × ℕ} {D K : ℕ} (hd : 0 < D)
    (hs : 0 < s.1 ∧ 0 < s.2) (h : timed D K s z) :
    (z.1 : ℚ) / D + 1 / ((s.1 : ℚ) / s.2) ≤ (z.2 : ℚ) / D ∧ (z.2 : ℚ) / D ≤ K := by
  have hp : (0 : ℚ) < D := by exact_mod_cast hd
  have ha : (0 : ℚ) < s.1 := by exact_mod_cast hs.1
  constructor
  · rw [one_div, inv_div]
    field_simp
    have h' : (z.1 : ℚ) * s.1 + D * s.2 ≤ z.2 * (s.1 : ℚ) := by exact_mod_cast h.1
    linarith
  · exact (div_le_iff₀ hp).mpr (by exact_mod_cast h.2)

private theorem reconstruct {i : Input} {D : ℕ} {L : Sheet} (h : checks i D L)
    (hg : PrecWellFormed i.1.1.2.1.length i.1.2 ∧ IsChains i.1) :
    WellFormed i ∧ MultipurposeUniformMachinesUnitChainsMakespanFeasible i := by
  obtain ⟨hd, hm, hl, hs, start, rows⟩ := h
  have all (j : ℕ) (hj : j < i.1.1.2.1.length) : ∃ r ∈ L, r.1.1 = j := by
    induction j with
    | zero => exact start.resolve_left hj.ne
    | succ j ih =>
      obtain ⟨r, hr, rfl⟩ := ih (by omega)
      exact (rows r hr).2.1.resolve_left hj.ne
  choose R mem idx using fun j : Fin i.1.1.2.1.length => all j j.isLt
  have row (j : Fin i.1.1.2.1.length) := (rows _ (mem j)).1
  have job (j : Fin i.1.1.2.1.length) : fits i.1.1.1 (R j).1.2 (i.1.1.2.1.get j) := by
    have := (row j).2.2.1
    rw [idx j, List.getD_eq_getElem _ _ j.isLt] at this
    exact this
  have jobs (J : JobData) (hJ : J ∈ i.1.1.2.1) : ∃ k, fits i.1.1.1 k J := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hJ
    exact ⟨_, job j⟩
  refine ⟨⟨⟨hm, ⟨rfl, ?_, ?_, ?_⟩, ?_, hg.1⟩, hg.2, hl.symm, hs⟩, ?_⟩
  · intro J hJ
    exact List.ne_nil_of_length_pos (by rw [(jobs J hJ).choose_spec.1]; decide)
  · intro J hJ o ho
    exact List.ne_nil_of_mem ((jobs J hJ).choose_spec.2 o ho).2.1
  · intro J hJ o ho v hv
    exact ((jobs J hJ).choose_spec.2 o ho).2.2 v hv
  · intro J hJ
    exact ⟨(jobs J hJ).choose_spec.1, fun o ho => ((jobs J hJ).choose_spec.2 o ho).1⟩
  let a (u : Operation i.1.1) := (R u.1).1.2 + 1
  let σ (u : Operation i.1.1) := ((R u.1).2.1 : ℚ) / D
  have op (u : Operation i.1.1) := (job u.1).2 _ (List.get_mem _ u.2)
  have done (u : Operation i.1.1) :
      completion i a σ u ≤ ((R u.1).2.2 : ℚ) / D ∧ ((R u.1).2.2 : ℚ) / D ≤ i.1.1.2.2 := by
    have hk := (row u.1).2.1
    have memS : i.2.getD (R u.1).1.2 (1, 1) ∈ i.2 := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem _
    have len : opLength i.1.1 u = 1 := (op u).1
    simp only [completion, len, Nat.cast_one, speed, a, Nat.add_sub_cancel]
    exact ticks_sound hd (hs _ memS) (row u.1).2.2.2
  have pair (u v : Operation i.1.1) := (rows _ (mem u.1)).2.2 _ (mem v.1)
  have before (u v : Operation i.1.1) (ht : (R u.1).2.2 ≤ (R v.1).2.1) :
      completion i a σ u ≤ σ v :=
    (done u).1.trans (div_le_div_of_nonneg_right (by exact_mod_cast ht) (Nat.cast_nonneg _))
  refine ⟨a, σ, fun u => (op u).2.1, fun u => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _), ?_, ?_, fun u => (done u).1.trans (done u).2⟩
  · intro u v ne eq
    rcases (pair u v).1 with same | diff | uv | vu
    · rw [idx, idx] at same
      obtain ⟨j, k⟩ := u
      obtain ⟨j', k'⟩ := v
      obtain rfl : j = j' := Fin.ext same
      have hk := (job j).1
      have : k = k' := Fin.ext (by omega)
      exact (ne (by rw [this])).elim
    · exact (diff (Nat.succ.inj eq)).elim
    · exact .inl (before u v uv)
    · exact .inr (before v u vu)
  · intro u v edge
    apply before u v ((pair u v).2 _)
    rw [idx, idx]
    exact edge

private def scale (i : Input) := (i.2.map Prod.fst).prod

private theorem ticks_complete {D K : ℕ} {s : ℕ × ℕ} {t u : ℚ}
    (ha : 0 < s.1) (div : s.1 ∣ D) (ht : 0 ≤ t)
    (eq : u = t + 1 / ((s.1 : ℚ) / s.2)) (hu : u ≤ K) :
    timed D K s (⌊t * D⌋₊, ⌊u * D⌋₊) := by
  constructor
  · obtain ⟨p, rfl⟩ := div
    have pos : (0 : ℚ) < s.1 := by exact_mod_cast ha
    have he : u * ↑(s.1 * p) = t * ↑(s.1 * p) + ↑(p * s.2) := by
      rw [eq, one_div, inv_div, add_mul]
      push_cast
      field_simp
    dsimp only
    rw [he, Nat.floor_add_natCast (mul_nonneg ht (Nat.cast_nonneg _))]
    exact le_of_eq (by ring)
  · apply Nat.floor_le_of_le
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

private theorem produce {i : Input} (hw : WellFormed i)
    (hf : MultipurposeUniformMachinesUnitChainsMakespanFeasible i) :
    ∃ L, L.length = i.1.1.2.1.length ∧ checks i (scale i) L := by
  obtain ⟨⟨hm, hshop, units, -⟩, -, hl, speeds⟩ := hw
  obtain ⟨a, σ, allowed, pos, disj, prec, last⟩ := hf
  let J := i.1.1.2.1
  let task (j : Fin J.length) : Operation i.1.1 :=
    ⟨j, 0, by rw [(units _ (List.get_mem _ j)).1]; decide⟩
  let D := scale i
  have hd : 0 < D := by
    apply List.prod_pos
    intro m hm'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm'
    exact (speeds s hs).1
  let tick (t : ℚ) := ⌊t * D⌋₊
  have mono : Monotone tick := fun _ _ h =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
  let r (j : Fin J.length) : Interval :=
    ((j, a (task j) - 1), tick (σ (task j)), tick (completion i a σ (task j)))
  have range (j : Fin J.length) := hshop.2.2.2 _ (List.get_mem _ j) _
    (List.get_mem _ (task j).2) _ (allowed (task j))
  have machine (j : Fin J.length) : (r j).1.2 + 1 = a (task j) :=
    Nat.sub_add_cancel (range j).1
  have good (j : Fin J.length) : valid i D (r j) := by
    have hk : (r j).1.2 < i.2.length := by
      rw [hl]
      exact Nat.lt_of_succ_le ((machine j).le.trans (range j).2)
    refine ⟨j.isLt, hk, ?_, ?_⟩
    · change fits _ _ (J.getD j.val [])
      rw [List.getD_eq_getElem _ _ j.isLt]
      obtain ⟨len, one⟩ := units _ (List.get_mem _ j)
      refine ⟨len, fun o ho => ⟨one o ho, ?_, hshop.2.2.2 _ (List.get_mem _ j) o ho⟩⟩
      obtain ⟨k, eq⟩ := List.mem_iff_get.mp ho
      have eqk : k = (task j).2 := by
        apply Fin.ext
        change k.val = 0
        have : J[j.val].length = 1 := len
        omega
      rw [← eq, eqk, machine]
      exact allowed (task j)
    · have mem : i.2.getD (r j).1.2 (1, 1) ∈ i.2 := by
        rw [List.getD_eq_getElem _ _ hk]
        exact List.getElem_mem _
      have one : opLength i.1.1 (task j) = 1 :=
        (units _ (List.get_mem _ j)).2 _ (List.get_mem _ (task j).2)
      exact ticks_complete (speeds _ mem).1 (List.dvd_prod (List.mem_map_of_mem mem))
        (pos (task j)) (by rw [completion, one, Nat.cast_one]; rfl) (last (task j))
  have cover (k : ℕ) (hk : k ≤ J.length) : covered J.length (List.ofFn r) k := by
    rcases hk.eq_or_lt with he | lt
    · exact .inl he
    · exact .inr ⟨r ⟨k, lt⟩, List.mem_ofFn.mpr ⟨⟨k, lt⟩, rfl⟩, rfl⟩
  refine ⟨List.ofFn r, List.length_ofFn, hd, hm, hl.symm, speeds, cover 0 (Nat.zero_le _), ?_⟩
  intro u hu
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
  refine ⟨good j, cover _ j.isLt, ?_⟩
  intro v hv
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hv
  refine ⟨?_, fun e => mono (prec (task j) (task k) e)⟩
  by_cases eq : (r j).1.1 = (r k).1.1
  · exact .inl eq
  by_cases same : (r j).1.2 = (r k).1.2
  · have ne : task j ≠ task k := fun he => eq (congrArg (fun t : Operation i.1.1 => t.1.val) he)
    have ha : a (task j) = a (task k) := by rw [← machine, ← machine, same]
    exact .inr (.inr ((disj _ _ ne ha).imp (fun h => mono h) (fun h => mono h)))
  exact .inr (.inl same)

/-! ### Witness length for a well-formed instance with a feasible schedule -/

private theorem scale_width (S : Network) :
    (S.map Prod.fst).prod.size ≤ (bitEncode S).length + 1 := by
  induction S with
  | nil => exact le_rfl
  | cons s S ih =>
    rw [List.map_cons, List.prod_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    exact (size_mul_le _ _).trans (by omega)

private noncomputable def budget : Polynomial ℕ :=
  let B := Polynomial.X + 1
  Polynomial.C 36 * B ^ 2 + Polynomial.C 13 * B + Polynomial.C 2

private theorem short_witness {i : Input} {T : Table} {L : Sheet}
    (hT : (bitEncode T).length ≤ i.1.1.2.1.length * (2 * (i.1.1.2.1.length * 3) + 1))
    (hlen : L.length = i.1.1.2.1.length) (hc : checks i (scale i) L) :
    (bitEncode (T, scale i, L)).length ≤ budget.eval (bitEncode i).length := by
  let B := (bitEncode i).length + 1
  have nd : (scale i).size ≤ B := (scale_width i.2).trans
    (Nat.add_le_add_right (PolyRaw.length_encode_snd_le i) 1)
  have nm : i.2.length ≤ B := (PolyRaw.length_le_encode_list i.2).trans
    ((PolyRaw.length_encode_snd_le i).trans (Nat.le_succ _))
  have data : i.1.1.2.1.length ≤ B ∧ i.1.1.2.2.size ≤ B := by
    have := PolyRaw.length_le_encode_list i.1.1.2.1
    simp only [B, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have bound (r : Interval) (hr : r ∈ L) : (bitEncode r).length ≤ 12 * B + 4 := by
    obtain ⟨hj, hk, -, ht, hu⟩ := (hc.2.2.2.2.2 r hr).1
    have j := (size_le_self _).trans (hj.le.trans data.1)
    have k := (size_le_self _).trans (hk.le.trans nm)
    have pos : 0 < (i.2.getD r.1.2 (1, 1)).1 := by
      rw [List.getD_eq_getElem _ _ hk]
      exact (hc.2.2.2.1 _ (List.getElem_mem _)).1
    have le : r.2.1 ≤ r.2.2 := Nat.le_of_mul_le_mul_right
      ((Nat.le_add_right _ _).trans ht) pos
    have f := (Nat.size_le_size hu).trans ((size_mul_le _ _).trans (Nat.add_le_add data.2 nd))
    have s := (Nat.size_le_size le).trans f
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have sheet := (PolyRaw.length_encode_list_le L _ bound).trans
    (Nat.mul_le_mul_right _ (hlen.le.trans data.1))
  have table : (bitEncode T).length ≤ B * (2 * (B * 3) + 1) := hT.trans (by gcongr <;> exact data.1)
  simp only [PolyRaw.length_encode_prod (T, scale i, L), PolyRaw.length_encode_prod (scale i, L),
    BinaryNatEncoding.length_bitEncode, budget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
  unfold B at table nd sheet
  linarith only [table, nd, sheet]

/-! ### Verification on decoded values -/

private def scheduleCheck (i : Input) (D : ℕ) (L : Sheet) : Bool :=
  @decide (checks i D L) (by unfold checks covered valid compatible fits timed; infer_instance)

private abbrev Certificate := Table × ℕ × Sheet

private def verify (z : Input × Certificate) :=
  graphCheck z.1.1.1.2.1.length z.1.1.2 z.2.1 && scheduleCheck z.1 z.2.2.1 z.2.2.2

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [graphCheck, scheduleCheck, checks, covered, valid, compatible, fits, timed,
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
    Bool.decide_iff_dist, beq_eq_decide, Bool.decide_eq_true, ne_eq, decide_not,
    decide_implies, dite_eq_ite, Bool.ite_true_right]
  fun_prop

/-- **`QMPM|chains;p_i=1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeUniformMachinesUnitChainsMakespan_mem_NP :
    multipurposeUniformMachinesUnitChainsMakespanDec ∈ Cslib.Complexity.NP := by
  have n := polyCanonical_nat
  have pair := polyCanonical_prod n n
  have network := polyCanonical_list pair
  have jobs := polyCanonical_list (polyCanonical_list (polyCanonical_prod n (polyCanonical_list n)))
  have input : PolyCanonical Input := polyCanonical_prod
    (polyCanonical_prod (polyCanonical_prod n (polyCanonical_prod jobs n)) network) network
  have cert : PolyCanonical Certificate := polyCanonical_prod
    (polyCanonical_list (polyCanonical_list polyCanonical_bool))
    (polyCanonical_prod n (polyCanonical_list (polyCanonical_prod pair pair)))
  have d := polyDecodable_nat
  have dp := polyDecodable_prod d d
  have dn := polyDecodable_list dp
  have dj := polyDecodable_list (polyDecodable_list (polyDecodable_prod d (polyDecodable_list d)))
  have input' : PolyDecodable Input := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_prod d (polyDecodable_prod dj d)) dn) dn
  have cert' : PolyDecodable Certificate := polyDecodable_prod
    (polyDecodable_list (polyDecodable_list polyDecodable_bool))
    (polyDecodable_prod d (polyDecodable_list (polyDecodable_prod dp dp)))
  refine mem_NP_of_polyRaw input input' cert cert'
    (P := fun i => WellFormed i ∧ MultipurposeUniformMachinesUnitChainsMakespanFeasible i)
    ?_ polyVerify ?_ budget ?_
  · intro x
    cases h : bitDecode (α := Input) x <;>
      simp [multipurposeUniformMachinesUnitChainsMakespanDec, h]
  · rintro i ⟨T, D, L⟩ h
    simp only [verify, Bool.and_eq_true, scheduleCheck, decide_eq_true_eq] at h
    exact reconstruct h.2 (graph_sound h.1)
  · rintro i ⟨hw, hf⟩
    obtain ⟨T, ht, bits⟩ := graph_complete hw
    obtain ⟨L, len, hc⟩ := produce hw hf
    refine ⟨(T, scale i, L), ?_, short_witness bits len hc⟩
    simp only [verify, Bool.and_eq_true, scheduleCheck, decide_eq_true_eq]
    exact ⟨ht, hc⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeUniformMachinesUnitChainsMakespan
