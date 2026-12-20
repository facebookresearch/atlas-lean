/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

/-!
# Three-machine unit-time open shop with chains and total tardiness belongs to NP

Each job row gives three start times and a half-open interval of the tardiness budget. Its width
`T` pays for this job: every start must be strictly below `d + T`. Disjoint ordered intervals
make this a local check. There is no need to remove idle time: `d + K` bounds every start in a
schedule meeting the budget and takes at most one more bit than the larger of `d` and `K`.

The second table records the source and target of each arc. Its third column of entries is
filled by the arc's position and its budget intervals can be empty. The same table check enforces
distinct starts on each machine and distinct sources and targets in the arc list. Strictly
increasing row labels let the verifier distinguish positions without assuming the decoded data
are distinct. Strict increase of start times along arcs rules out cycles.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsTotalTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MaximumWeightConnectedSubgraph (length_encode_list_le size_decodeNat_le frames_of_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Tables and their mathematical specification -/

-- Label, three entries, endpoints of the budget interval, width, adjusted due date.
private abbrev Row := ℕ × (ℕ × ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ
private abbrev Certificate := List Row × List Row
private abbrev Bits := List Bool
private def val (r : Row) (k : Fin 3) : ℕ := ![r.2.1.1, r.2.1.2.1, r.2.1.2.2] k
private def lo (r : Row) := r.2.2.1.1
private def hi (r : Row) := r.2.2.1.2
private def width (r : Row) := r.2.2.2.1
private def limit (r : Row) := r.2.2.2.2

private def Ordered {n : ℕ} (r : Fin n → Row) : Prop :=
  (∀ i, 0 < (r i).1 ∧ lo (r i) ≤ hi (r i)) ∧
  (∀ ⦃i j⦄, i < j → (r i).1 < (r j).1 ∧ hi (r i) ≤ lo (r j)) ∧
  ∀ k, Function.Injective fun i => val (r i) k

private def Job (K d : ℕ) (r : Row) : Prop :=
  lo r + width r = hi r ∧ d + width r = limit r ∧ hi r ≤ K ∧
    Function.Injective (val r) ∧ ∀ k, val r k < limit r

private def Arc {n : ℕ} (r : Fin n → Row) (a : ℕ × ℕ) (b : Row) : Prop :=
  val b 0 = a.1 ∧ val b 1 = a.2 ∧ ∃ (u : a.1 < n) (v : a.2 < n),
    ∀ k l, val (r ⟨a.1, u⟩) k < val (r ⟨a.2, v⟩) l

private def Valid (i : F3UnitChainsLateJobsInstance) (c : Certificate) : Prop :=
  ∃ (r : Fin i.1.length → Row) (b : Fin i.2.1.length → Row),
    c = (List.ofFn r, List.ofFn b) ∧ Ordered r ∧ Ordered b ∧
    (∀ j, Job i.2.2 (i.1.get j) (r j)) ∧ ∀ j, Arc r (i.2.1.get j) (b j)

private theorem budget {n : ℕ} {r : Fin n → Row} (hr : Ordered r)
    (h : ∀ j, lo (r j) + width (r j) = hi (r j)) (s : Finset (Fin n))
    (K : ℕ) (hK : ∀ j ∈ s, hi (r j) ≤ K) : ∑ j ∈ s, width (r j) ≤ K := by
  induction s using Finset.induction_on_max generalizing K with
  | empty => simp
  | insert a s ha ih =>
    have hnot : a ∉ s := fun hmem => lt_irrefl _ (ha _ hmem)
    rw [Finset.sum_insert hnot, Nat.add_comm]
    calc
      _ ≤ lo (r a) + width (r a) := Nat.add_le_add_right
        (ih _ fun j hj => (hr.2.1 (ha j hj)).2) _
      _ ≤ K := (h a).trans_le (hK _ (Finset.mem_insert_self _ _))

private theorem sound {i : F3UnitChainsLateJobsInstance} {c : Certificate} (hc : Valid i c) :
    WellFormed i ∧ O3UnitChainsTotalTardinessFeasible i := by
  obtain ⟨r, b, -, hr, hb, jobs, arcs⟩ := hc
  let σ := fun k j => val (r j) k
  have hu : Function.Injective fun j => (i.2.1.get j).1 := fun j l h =>
    hb.2.2 0 ((arcs j).1.trans (h.trans (arcs l).1.symm))
  have hv : Function.Injective fun j => (i.2.1.get j).2 := fun j l h =>
    hb.2.2 1 ((arcs j).2.1.trans (h.trans (arcs l).2.1.symm))
  have he : ∀ a ∈ i.2.1, ∃ (u : a.1 < i.1.length) (v : a.2 < i.1.length),
      ∀ k l, σ k ⟨a.1, u⟩ < σ l ⟨a.2, v⟩ := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact (arcs j).2.2
  refine ⟨⟨List.nodup_iff_injective_get.mpr (fun _ _ h => hu (congrArg Prod.fst h)),
    ?_, ?_, ?_, ?_⟩, σ, ⟨hr.2.2, fun j => (jobs j).2.2.2.1, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨u, v, -⟩ := he a ha
    exact ⟨u, v⟩
  · intro a ha d hd h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hd
    exact congrArg _ (hu h)
  · intro a ha d hd h
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hd
    exact congrArg _ (hv h)
  · let rank (a : ℕ) := if h : a < i.1.length then σ 0 ⟨a, h⟩ else 0
    have inc : ∀ {a d}, (a, d) ∈ i.2.1 → rank a < rank d := by
      intro a d h
      obtain ⟨u, v, hlt⟩ := he (a, d) h
      simpa [rank, show a < i.1.length from u, show d < i.1.length from v] using hlt 0 0
    have path : ∀ {a d}, Relation.TransGen (fun x y => (x, y) ∈ i.2.1) a d → rank a < rank d := by
      intro a d h
      induction h with
      | single h => exact inc h
      | tail _ h ih => exact ih.trans (inc h)
    exact fun a h => lt_irrefl _ (path h)
  · intro j l h k m
    obtain ⟨_, _, hlt⟩ := he (j.val, l.val) h
    exact hlt k m
  · refine (Finset.sum_le_sum (g := fun j => width (r j)) ?_).trans
      (budget hr (fun j => (jobs j).1) _ _ (fun j _ => (jobs j).2.2.1))
    intro j _
    apply Nat.sub_le_iff_le_add.mpr
    rw [Nat.add_comm, (jobs j).2.1]
    exact Finset.sup_le fun k _ => (jobs j).2.2.2.2 k

/-! ### Constructing the tables -/

private def jobRow (d : List ℕ) (σ : Fin 3 → Fin d.length → ℕ) (j : Fin d.length) : Row :=
  let cost := fun l => completionTime (fun _ _ => 1) (fun l k => σ k l) l - d.get l
  let p := ∑ l ∈ Finset.univ.filter (· < j), cost l
  (j.val + 1, (σ 0 j, σ 1 j, σ 2 j), (p, p + cost j), cost j, d.get j + cost j)

private def arcRow (es : List (ℕ × ℕ)) (j : Fin es.length) : Row :=
  (j.val + 1, ((es.get j).1, (es.get j).2, j.val), (0, 0), 0, 0)

private theorem val_jobRow {d : List ℕ} (σ : Fin 3 → Fin d.length → ℕ) (j : Fin d.length)
    (k : Fin 3) : val (jobRow d σ j) k = σ k j := by fin_cases k <;> rfl

private theorem complete {i : F3UnitChainsLateJobsInstance} (hw : WellFormed i)
    {σ : Fin 3 → Fin i.1.length → ℕ} (hs : IsUnitOpenShopSchedule 3 i.1.length i.2.1 σ)
    (hc : ∑ j, (completionTime (fun _ _ => 1) (fun l k => σ k l) j - i.1.get j) ≤ i.2.2) :
    Valid i (List.ofFn (jobRow i.1 σ), List.ofFn (arcRow i.2.1)) := by
  let r := jobRow i.1 σ
  let cost := fun j => completionTime (fun _ _ => 1) (fun l k => σ k l) j - i.1.get j
  have bound (j : Fin i.1.length) (s : Finset (Fin i.1.length)) (h : ∀ l ≤ j, l ∈ s) :
      hi (r j) ≤ ∑ l ∈ s, cost l := by
    change (∑ l ∈ Finset.univ.filter (· < j), cost l) + cost j ≤ _
    rw [Nat.add_comm, ← Finset.sum_insert (by simp : j ∉ Finset.univ.filter (· < j))]
    apply Finset.sum_le_sum_of_subset
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact h l (hl.elim le_of_eq le_of_lt)
  have hinj := List.nodup_iff_injective_get.mp hw.1
  refine ⟨r, arcRow i.2.1, rfl, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun j => ⟨Nat.succ_pos _, Nat.le_add_right _ _⟩
  · intro j l hjl
    exact ⟨Nat.succ_lt_succ hjl, bound j (Finset.univ.filter (· < l))
      fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.trans_lt hjl⟩⟩
  · intro k j l h
    apply hs.1 k
    simpa only [r, val_jobRow] using h
  · exact fun j => ⟨Nat.succ_pos _, le_rfl⟩
  · exact fun _ _ h => ⟨Nat.succ_lt_succ h, le_rfl⟩
  · intro k j l h
    fin_cases k
    · exact hinj (hw.2.2.1 _ (List.get_mem _ j) _ (List.get_mem _ l) h)
    · exact hinj (hw.2.2.2.1 _ (List.get_mem _ j) _ (List.get_mem _ l) h)
    · exact Fin.ext h
  · intro j
    refine ⟨rfl, rfl, (bound j _ (fun _ _ => Finset.mem_univ _)).trans hc, ?_, ?_⟩
    · intro k l h
      apply hs.2.1 j
      simpa only [r, val_jobRow] using h
    · intro k
      rw [val_jobRow]
      have h : σ k j + 1 ≤ completionTime (fun _ _ => 1) (fun l m => σ m l) j :=
        Finset.le_sup (f := fun m => σ m j + 1) (Finset.mem_univ k)
      simp only [limit, r, jobRow]
      omega
  · intro j
    obtain ⟨u, v⟩ := hw.2.1 _ (List.get_mem _ j)
    refine ⟨rfl, rfl, u, v, fun k l => ?_⟩
    simp only [r, val_jobRow]
    exact hs.2.2 ⟨_, u⟩ ⟨_, v⟩ (List.get_mem _ j) k l

/-! ### Checking the binary encodings -/

private def test3 (f : Fin 3 → Bool) := f 0 && f 1 && f 2

private theorem test3_iff {f : Fin 3 → Bool} : test3 f = true ↔ ∀ k, f k = true := by
  simp only [test3, Bool.and_eq_true]
  refine ⟨?_, fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩
  intro h k
  fin_cases k
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private def readRow (x : Bits) : Row :=
  let t := firstFrame (afterFrame x)
  let b := firstFrame (afterFrame (afterFrame x))
  let z := afterFrame (afterFrame (afterFrame x))
  (decodeNat (firstFrame x), (decodeNat (firstFrame t), decodeNat (firstFrame (afterFrame t)),
    decodeNat (afterFrame (afterFrame t))), (decodeNat (firstFrame b), decodeNat (afterFrame b)),
    decodeNat (firstFrame z), decodeNat (afterFrame z))

private theorem readRow_eq {x : Bits} {r : Row} (h : bitDecode x = some r) : readRow x = r := by
  obtain ⟨a, t, b, w, z⟩ := r
  obtain ⟨ha, h₁⟩ := decode_pair_fields h
  obtain ⟨ht, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hb, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hw, hz⟩ := decode_pair_fields h₃
  obtain ⟨ht₁, ht'⟩ := decode_pair_fields ht
  obtain ⟨ht₂, ht₃⟩ := decode_pair_fields ht'
  obtain ⟨hb₁, hb₂⟩ := decode_pair_fields hb
  have eq : ∀ {s : Bits} {a : ℕ}, bitDecode s = some a → decodeNat s = a :=
    fun hs => Option.some.inj hs
  simp only [readRow, eq ha, eq ht₁, eq ht₂, eq ht₃, eq hb₁, eq hb₂, eq hw, eq hz]

-- Pad opposite ends with a zero label so that `all2` checks neighbours even for an empty table.
-- Actual rows have positive labels, so only the last step can end at the marker.
private def marker : Row := (0, (0, 0, 0), (0, 0), 0, 0)

private def step (_ x y : Bits) :=
  decide ((readRow y).1 = 0) || (decide ((readRow x).1 < (readRow y).1) &&
    !decide (lo (readRow y) < hi (readRow x)))

private def separate (x y : Bits) :=
  decide ((readRow x).1 = (readRow y).1) ||
    test3 fun k => !decide (val (readRow x) k = val (readRow y) k)

private def rowCheck (w x : Bits) :=
  decide (0 < (readRow x).1) && !decide (hi (readRow x) < lo (readRow x)) && allF separate x w

private def table (w : Bits) :=
  allF rowCheck w w && all2 step [] (delimit (bitEncode marker) ++ w)
    (w ++ delimit (bitEncode marker))

private def jobCheck (K d x : Bits) :=
  let a := readRow x
  decide (lo a + width a = hi a) && decide (decodeNat d + width a = limit a) &&
    !decide (decodeNat K < hi a) &&
    (test3 fun k => test3 fun l => decide (k = l) || !decide (val a k = val a l)) &&
    test3 fun k => decide (val a k < limit a)

private def arcCheck (w e x : Bits) :=
  let u := firstFrame e
  let v := afterFrame e
  decide (val (readRow x) 0 = decodeNat u) && decide (val (readRow x) 1 = decodeNat v) &&
    frameLt u w && frameLt v w && test3 fun k => test3 fun l =>
      decide (val (readRow (frameAt u w)) k < val (readRow (frameAt v w)) l)

private def verify (q : Bits × Bits) :=
  let x := q.1
  let w := firstFrame q.2
  let z := afterFrame q.2
  (bitDecode (α := F3UnitChainsLateJobsInstance) x).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && table w && table z &&
    all2 jobCheck (afterFrame (afterFrame x)) (firstFrame x) w &&
    all2 arcCheck w (firstFrame (afterFrame x)) z

/-! ### Interpreting the frame checks -/

private theorem allF_iff {α : Type} [BitstringEncoding α] {xs : List α} {x c : Bits}
    {P : Bits → Bits → Bool} {Q : α → Prop} (h : bitDecode x = some xs)
    (e : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c x = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h (fun b a hb => by
    rw [Bool.eq_iff_iff, e b a hb, decide_eq_true_iff])]
  simp only [List.all_eq_true, decide_eq_true_iff]

private theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {xs : List α} {ys : List β} {x y c : Bits} {P : Bits → Bits → Bits → Bool}
    {Q : α → β → Prop} (hx : bitDecode x = some xs) (hy : bitDecode y = some ys)
    (e : ∀ u v a b, bitDecode u = some a → bitDecode v = some b → (P c u v = true ↔ Q a b)) :
    all2 P c x y = true ↔ List.Forall₂ Q xs ys := by
  classical
  rw [all2_decode (Q := fun a b => decide (Q a b)) hx hy (fun u v a b hu hv => by
    rw [Bool.eq_iff_iff, e u v a b hu hv, decide_eq_true_iff]), List.forall₂_iff_zip]
  simp [List.all_eq_true]

private theorem aligned_iff {α : Type} {xs : List α} {ys : List Row} {Q : α → Row → Prop} :
    List.Forall₂ Q xs ys ↔
      ∃ r : Fin xs.length → Row, ys = List.ofFn r ∧ ∀ j, Q (xs.get j) (r j) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨h, he⟩
    refine ⟨fun j => ys.get (j.cast h), ?_, fun j => he _ j.isLt _⟩
    apply List.ext_getElem
    · simp [h]
    · intros; simp
  · rintro ⟨r, rfl, he⟩
    exact ⟨by simp, fun j hj _ => by simpa using he ⟨j, hj⟩⟩

private def Next (a b : Row) := b.1 = 0 ∨ a.1 < b.1 ∧ hi a ≤ lo b

private theorem step_iff {w : Bits} {rs : List Row} (hw : bitDecode w = some rs) :
    all2 step [] (delimit (bitEncode marker) ++ w) (w ++ delimit (bitEncode marker)) = true ↔
      (marker :: rs ++ [marker]).IsChain Next := by
  have h₁ : bitDecode (delimit (bitEncode marker) ++ w) = some (marker :: rs) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]; rfl
  have h₂ : bitDecode (w ++ delimit (bitEncode marker)) = some (rs ++ [marker]) := by
    obtain ⟨ps, rfl, hp⟩ := frames_of_decode hw
    have he : (ps.map delimit).flatten ++ delimit (bitEncode marker) =
        ((ps ++ [bitEncode marker]).map delimit).flatten := by simp
    rw [he]
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂]
    exact List.rel_append hp (.cons (bitDecode_bitEncode _) .nil)
  rw [List.isChain_cons_append_singleton_iff_forall₂]
  apply all2_iff h₁ h₂
  intro u v a b hu hv
  simp [step, Next, readRow_eq hu, readRow_eq hv]

private theorem table_iff {w : Bits} {n : ℕ} {r : Fin n → Row}
    (hw : bitDecode w = some (List.ofFn r)) : table w = true ↔ Ordered r := by
  have row : ∀ x a, bitDecode x = some a → (rowCheck w x = true ↔
      (0 < a.1 ∧ lo a ≤ hi a) ∧ ∀ b ∈ List.ofFn r, a.1 = b.1 ∨ ∀ k, val a k ≠ val b k) := by
    intro x a ha
    simp only [rowCheck, Bool.and_eq_true, readRow_eq ha, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    refine and_congr_right fun _ => allF_iff hw ?_
    intro y b hb
    simp [separate, readRow_eq ha, readRow_eq hb, test3_iff]
  rw [table, Bool.and_eq_true, step_iff hw, allF_iff hw row, List.forall_mem_ofFn_iff]
  simp only [List.forall_mem_ofFn_iff]
  let R := fun a b : Row => a.1 < b.1 ∧ hi a ≤ lo b ∧ lo b ≤ hi b
  have : Trans R R R := ⟨fun h g => ⟨h.1.trans g.1, h.2.1.trans (h.2.2.trans g.2.1), g.2.2⟩⟩
  constructor
  · rintro ⟨h, hc⟩
    have h' : (List.ofFn r).IsChain Next := (List.isChain_append.mp hc).1.tail
    have hp : (List.ofFn r).Pairwise R := by
      apply List.IsChain.pairwise
      refine h'.imp_of_mem_imp fun a b _ hb hab => ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      obtain ⟨hlt, hle⟩ := hab.resolve_left (h j).1.1.ne'
      exact ⟨hlt, hle, (h j).1.2⟩
    have hs : StrictMono fun i => (r i).1 := fun _ _ hij => (List.pairwise_ofFn.mp hp hij).1
    refine ⟨fun i => (h i).1, fun i j hij => ⟨hs hij, (List.pairwise_ofFn.mp hp hij).2.1⟩, ?_⟩
    intro k i j he
    exact hs.injective (((h i).2 j).resolve_right fun hn => hn k he)
  · rintro ⟨h, ho, hinj⟩
    refine ⟨fun i => ⟨h i, fun j => ?_⟩, ?_⟩
    · by_cases hij : i = j
      · exact .inl (by rw [hij])
      · exact .inr fun k he => hij (hinj k he)
    · have hp : (marker :: List.ofFn r).Pairwise Next := by
        rw [List.pairwise_cons, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
        exact ⟨fun j => .inr ⟨(h j).1, Nat.zero_le _⟩, fun _ _ hij => .inr (ho hij)⟩
      exact List.isChain_append.mpr ⟨hp.isChain, by simp, fun _ _ y hy => by
        have : marker = y := by simpa using hy
        subst y
        exact .inl rfl⟩

private theorem jobCheck_iff {K d x : Bits} {m a : ℕ} {b : Row}
    (hK : bitDecode K = some m) (hd : bitDecode d = some a) (hx : bitDecode x = some b) :
    jobCheck K d x = true ↔ Job m a b := by
  have hm : decodeNat K = m := Option.some.inj hK
  have ha : decodeNat d = a := Option.some.inj hd
  simp only [jobCheck, Job, readRow_eq hx, hm, ha, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, test3_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr ?_ Iff.rfl
  exact ⟨fun h k l he => (h k l).resolve_right (not_not.mpr he), fun h k l =>
    or_iff_not_imp_left.mpr fun hn he => hn (h he)⟩

private theorem arcCheck_iff {w e x : Bits} {n : ℕ} {r : Fin n → Row} {a : ℕ × ℕ} {b : Row}
    (hw : bitDecode w = some (List.ofFn r)) (he : bitDecode e = some a)
    (hx : bitDecode x = some b) : arcCheck w e x = true ↔ Arc r a b := by
  obtain ⟨hu, hv⟩ := decode_pair_fields he
  have u : decodeNat (firstFrame e) = a.1 := Option.some.inj hu
  have v : decodeNat (afterFrame e) = a.2 := Option.some.inj hv
  simp only [arcCheck, Arc, readRow_eq hx, Bool.and_eq_true, test3_iff, frameLt_decode hw,
    decide_eq_true_eq, List.length_ofFn, u, v, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases ha : a.1 < n
  · by_cases hb : a.2 < n
    · have h₁ := readRow_eq (frameAt_decode hw (j := firstFrame e) (by simpa [u] using ha))
      have h₂ := readRow_eq (frameAt_decode hw (j := afterFrame e) (by simpa [v] using hb))
      simp [h₁, h₂, u, v, ha, hb]
    · simp [hb]
  · simp [ha]

private theorem verify_iff {x y : Bits} {i : F3UnitChainsLateJobsInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hy : bitDecode y = some c) : verify (x, y) = true ↔ Valid i c := by
  obtain ⟨hd, ht⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields ht
  obtain ⟨hw, hz⟩ := decode_pair_fields hy
  have hj := all2_iff (P := jobCheck) (Q := Job i.2.2) hd hw
    (fun _ _ _ _ => jobCheck_iff hk)
  simp only [verify, hx, hy, Option.isSome_some, Bool.and_eq_true, true_and, hj, aligned_iff]
  constructor
  · rintro ⟨⟨⟨tw, tz⟩, r, er, jobs⟩, arcs⟩
    rw [er] at hw
    rw [all2_iff he hz (fun _ _ _ _ => arcCheck_iff hw), aligned_iff] at arcs
    obtain ⟨b, eb, harcs⟩ := arcs
    rw [eb] at hz
    exact ⟨r, b, Prod.ext er eb, (table_iff hw).mp tw, (table_iff hz).mp tz, jobs, harcs⟩
  · rintro ⟨r, b, rfl, hr, hb, jobs, arcs⟩
    refine ⟨⟨⟨(table_iff hw).mpr hr, (table_iff hz).mpr hb⟩, r, rfl, jobs⟩, ?_⟩
    rw [all2_iff he hz (fun _ _ _ _ => arcCheck_iff hw), aligned_iff]
    exact ⟨b, rfl, arcs⟩

/-! ### Polynomial time on arbitrary input strings -/

private theorem polyTest3 {f : Bits → Fin 3 → Bool} (h : ∀ k, IsPolyTime fun s => f s k) :
    IsPolyTime fun s => test3 (f s) :=
  combine Bool.and (combine Bool.and (h 0) (h 1)) (h 2)

private theorem polyVal {x : Bits → Bits} (h : IsPolyTime x) (k : Fin 3) :
    ∃ p : Bits → Bits, IsPolyTime p ∧ ∀ s, val (readRow (x s)) k = decodeNat (p s) := by
  have t := (h.comp polyAfterFrame).comp polyFirstFrame
  fin_cases k
  · exact ⟨_, t.comp polyFirstFrame, fun _ => rfl⟩
  · exact ⟨_, (t.comp polyAfterFrame).comp polyFirstFrame, fun _ => rfl⟩
  · exact ⟨_, (t.comp polyAfterFrame).comp polyAfterFrame, fun _ => rfl⟩

private theorem polyTable {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun s => table (w s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := a.comp f
  have y := a.comp a
  have hs : IsPolyTime fun s => separate (firstFrame s) (afterFrame s) := by
    unfold separate
    refine combine Bool.or (polyNatEq (f.comp f) (a.comp f)) ?_
    apply polyTest3
    intro k
    obtain ⟨_, hu, eu⟩ := polyVal f k
    obtain ⟨_, hv, ev⟩ := polyVal a k
    simp only [eu, ev]
    exact polyNotB (polyNatEq hu hv)
  have b := (y.comp a).comp f
  have hr : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatLt (polyConst []) x)
      (polyNotB (polyNatLt (b.comp a) (b.comp f)))) (polyAllF hs a f)
  have ht : IsPolyTime fun s => step (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (y.comp f) (polyConst []))
      (combine Bool.and (polyNatLt (x.comp f) (y.comp f)) (polyNotB (polyNatLt
        ((((y.comp a).comp a).comp f).comp f) ((((x.comp a).comp a).comp f).comp a))))
  exact combine Bool.and (polyAllF hr hw hw) (polyAll2 ht (polyConst [])
    (polyPack (polyConst (bitEncode marker)) hw)
    (StreamScan.polyAppend hw (polyConst (delimit (bitEncode marker)))))

private theorem polyJob : IsPolyTime fun s => jobCheck (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := a.comp a
  have b := ((x.comp a).comp a).comp f
  have t := ((x.comp a).comp a).comp a
  have hw := t.comp f
  have hl := t.comp a
  unfold jobCheck
  dsimp only
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (ResourceConstrainedScheduling.polyAddEq (b.comp f) hw (b.comp a))
    (ResourceConstrainedScheduling.polyAddEq (a.comp f) hw hl))
    (polyNotB (polyNatLt f (b.comp a)))) ?_) ?_
  · apply polyTest3
    intro k
    apply polyTest3
    intro l
    obtain ⟨_, hu, eu⟩ := polyVal x k
    obtain ⟨_, hv, ev⟩ := polyVal x l
    simp only [Function.comp_def] at eu ev
    simp only [eu, ev]
    exact combine Bool.or (polyHead (polyConst [decide (k = l)])) (polyNotB (polyNatEq hu hv))
  · apply polyTest3
    intro k
    obtain ⟨_, hu, eu⟩ := polyVal x k
    simp only [Function.comp_def] at eu
    simp only [eu]
    exact polyNatLt hu hl

private theorem polyArc : IsPolyTime fun s => arcCheck (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have u := (a.comp f).comp f
  have v := (a.comp f).comp a
  have t := ((a.comp a).comp a).comp f
  unfold arcCheck
  dsimp only
  refine combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (t.comp f) u) (polyNatEq ((t.comp a).comp f) v))
    (polyFrameLt u f)) (polyFrameLt v f)) ?_
  apply polyTest3
  intro k
  apply polyTest3
  intro l
  obtain ⟨_, hu, eu⟩ := polyVal (polyFrameAt u f) k
  obtain ⟨_, hv, ev⟩ := polyVal (polyFrameAt v f) l
  simp only [Function.comp_def] at eu ev
  simp only [eu, ev]
  exact polyNatLt hu hv

private theorem polyVerify : IsPolyTime verify := by
  have n := polyDecodable_nat
  have p := polyDecodable_prod n n
  have hrow : PolyDecodable Row := polyDecodable_prod n
    (polyDecodable_prod (polyDecodable_prod n p) (polyDecodable_prod p p))
  have hi : PolyDecodable F3UnitChainsLateJobsInstance := polyDecodable_prod
    (polyDecodable_list n) (polyDecodable_prod (polyDecodable_list p) n)
  have hc := polyDecodable_prod (polyDecodable_list hrow) (polyDecodable_list hrow)
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := f.comp hu
  have y := a.comp hu
  have w := y.comp f
  have z := y.comp a
  have check := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ x) (hc _ y)) (polyTable w)) (polyTable z))
    (polyAll2 polyJob ((x.comp a).comp a) (x.comp f) w))
    (polyAll2 polyArc w ((x.comp a).comp f) z)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw check ?_
  rintro ⟨s, t⟩
  have e : bitEncode (s, t) = delimit (bitEncode s) ++ bitEncode t := rfl
  simp only [Function.comp_apply, e, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### Length of the witness -/

private theorem rowBound (r : Row) (m : ℕ) (h₁ : r.1.size ≤ m)
    (hv : ∀ k, (val r k).size ≤ m) (hp : (lo r).size ≤ m) (hq : (hi r).size ≤ m)
    (ht : (width r).size ≤ m) (hl : (limit r).size ≤ m) :
    (bitEncode r).length ≤ 21 * m + 10 := by
  obtain ⟨i, ⟨a, b, c⟩, ⟨p, q⟩, t, l⟩ := r
  have ha : a.size ≤ m := hv 0
  have hb : b.size ≤ m := hv 1
  have hc : c.size ≤ m := hv 2
  simp only [lo, hi, width, limit] at hp hq ht hl
  change i.size ≤ m at h₁
  have pair (α β : Type) [BitstringEncoding α] [BitstringEncoding β] (x : α) (y : β) :
      bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [pair, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem short {i : F3UnitChainsLateJobsInstance} {x : Bits} (hx : bitDecode x = some i)
    {σ : Fin 3 → Fin i.1.length → ℕ}
    (hc : Valid i (List.ofFn (jobRow i.1 σ), List.ofFn (arcRow i.2.1))) :
    (bitEncode (List.ofFn (jobRow i.1 σ), List.ofFn (arcRow i.2.1))).length ≤
      256 * (x.length + 2) ^ 2 := by
  obtain ⟨r, b, eq, _, _, jobs, arcs⟩ := hc
  simp only [Prod.mk.injEq, List.ofFn_inj] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have hn := decoded_fst_list_length_le hx
  have he := decoded_middle_list_length_le hx
  have input : i.2.2.size ≤ x.length + 1 ∧ ∀ j, (i.1.get j).size ≤ x.length + 1 := by
    obtain ⟨d, rest, rfl, hd, hrest⟩ := decoded_pair_parts hx
    obtain ⟨e, k, rfl, _, hk⟩ := decoded_pair_parts hrest
    have hk' : decodeNat k = i.2.2 := Option.some.inj hk
    have sk := size_decodeNat_le k
    rw [hk'] at sk
    have hd' := sum_le_of_decode (fun a : ℕ => a.size - 1) (fun p a ha => by
      have heq : decodeNat p = a := Option.some.inj ha
      rw [← heq]
      exact Nat.sub_le_iff_le_add.mpr (size_decodeNat_le p)) hd
    simp only [List.length_append, length_delimit]
    refine ⟨by omega, fun j => ?_⟩
    have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ => a.size - 1)
      (List.get_mem i.1 j))
    omega
  let m := x.length + 2
  have small : ∀ a ≤ x.length, Nat.size a ≤ m := fun a h =>
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (h.trans (Nat.le_add_right _ _))
  have hj : ∀ a ∈ List.ofFn (jobRow i.1 σ), (bitEncode a).length ≤ 21 * m + 10 := by
    rw [List.forall_mem_ofFn_iff]
    intro j
    let a := jobRow i.1 σ j
    obtain ⟨ht, hl, hq, _, hv⟩ := jobs j
    have hp : lo a ≤ i.2.2 := (Nat.le_add_right _ _).trans (ht.trans_le hq)
    have hw : width a ≤ i.2.2 := (Nat.le_add_left _ _).trans (ht.trans_le hq)
    have sm : ∀ z ≤ i.2.2, Nat.size z ≤ m := fun z hz =>
      (Nat.size_le_size hz).trans (input.1.trans (Nat.le_succ _))
    have sl : (limit a).size ≤ m := by
      have h₁ := Nat.size_le.mp (input.2 j)
      have h₂ := Nat.size_le.mp input.1
      change (limit a).size ≤ x.length + 1 + 1
      rw [Nat.size_le, pow_succ]
      change i.1.get j + width a = limit a at hl
      omega
    exact rowBound a m (small _ (j.isLt.trans_le hn))
      (fun k => (Nat.size_le_size (hv k).le).trans sl) (sm _ hp) (sm _ hq) (sm _ hw) sl
  have ha : ∀ a ∈ List.ofFn (arcRow i.2.1), (bitEncode a).length ≤ 21 * m + 10 := by
    rw [List.forall_mem_ofFn_iff]
    intro j
    obtain ⟨_, _, u, v, _⟩ := arcs j
    have hzero := small 0 (Nat.zero_le _)
    refine rowBound _ _ (small _ (j.isLt.trans_le he)) ?_ hzero hzero hzero hzero
    intro k
    fin_cases k
    · exact small _ (u.le.trans hn)
    · exact small _ (v.le.trans hn)
    · exact small _ (j.isLt.le.trans he)
  have h₁ := length_encode_list_le _ _ hj
  have h₂ := length_encode_list_le _ _ ha
  rw [List.length_ofFn] at h₁ h₂
  have h₃ := h₁.trans (Nat.mul_le_mul_right _ hn)
  have h₄ := h₂.trans (Nat.mul_le_mul_right _ he)
  change (delimit (bitEncode (List.ofFn (jobRow i.1 σ))) ++
    bitEncode (List.ofFn (arcRow i.2.1))).length ≤ _
  rw [List.length_append, length_delimit]
  dsimp only [m] at h₃ h₄
  nlinarith

/-- **OPEN SHOP `O3|p_ij=1;chains|ΣT_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem o3UnitChainsTotalTardiness_mem_NP :
    o3UnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 256 * (Polynomial.X + Polynomial.C 2) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x with
  | none => simp [o3UnitChainsTotalTardinessDec, hx, verify]
  | some i =>
    simp only [o3UnitChainsTotalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hs, hc⟩
      have h := complete hw hs hc
      refine ⟨_, ?_, (verify_iff hx (bitDecode_bitEncode _)).mpr h⟩
      simpa using short hx h
    · rintro ⟨w, _, hw⟩
      cases hy : bitDecode (α := Certificate) w with
      | none => simp [verify, hy] at hw
      | some c => exact sound ((verify_iff hx hy).mp hw)

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsTotalTardiness
