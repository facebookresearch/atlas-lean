/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CuttingStockDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.InternalMacroDataCompressionFixedPointerCost
import CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# CUTTING STOCK belongs to NP

Compress a packing by minimizing the support of its multiplicities. On that support,
subset sums of the patterns (augmented with a bin counter) must all be different. They
fit in the box bounded by the demands and bin count, so the logarithm of its volume
bounds the number of patterns. No loop of the verifier ranges over the bins.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CuttingStock

/-! ### Sparsifying a sum of nonnegative integer vectors -/

open Finset in
private theorem compress {I J : Type} [Fintype I] [Fintype J] (v : I → J → ℕ) (n : ℕ)
    (bound : ∀ j, ∑ i, v i j < 2 ^ n) :
    ∃ l : List (ℕ × I), l.length ≤ n * Fintype.card J ∧ (∀ p ∈ l, 0 < p.1) ∧
      ∀ j, (l.map fun p => p.1 * v p.2 j).sum = ∑ i, v i j := by
  classical
  let supp := fun m : I → ℕ => univ.filter fun i => 0 < m i
  let good := fun m : I → ℕ => ∀ j, ∑ i, m i * v i j = ∑ i, v i j
  have ex : ∃ k, ∃ m, good m ∧ (supp m).card = k :=
    ⟨_, fun _ => 1, fun j => by simp, rfl⟩
  obtain ⟨m, hm, hmin⟩ := Nat.find_spec ex
  let s := supp m
  -- Move as many copies as possible from A to B. If A is not contained in B,
  -- the least multiplicity in the difference disappears.
  have sub {A B : Finset I} (ha : A ⊆ s) (hb : B ⊆ s)
      (he : ∀ j, ∑ i ∈ A, v i j = ∑ i ∈ B, v i j) : A ⊆ B := by
    by_contra h
    obtain ⟨a, ha', hleast⟩ := exists_min_image (A \ B) m (sdiff_nonempty.mpr h)
    let inc := fun (T : Finset I) i => if i ∈ T then m a else 0
    let u := fun i => m i + inc B i - inc A i
    have bal (i : I) : u i + inc A i = m i + inc B i := by
      apply Nat.sub_add_cancel
      by_cases hi : i ∈ A \ B
      · have := hleast i hi
        simp only [inc, ite_eq_left (mem_sdiff.mp hi).1]
        omega
      · simp only [mem_sdiff, not_and, not_not] at hi
        by_cases hi' : i ∈ A <;> simp [inc, hi', show i ∈ A → i ∈ B from hi]
    have mass (T : Finset I) (j : J) : ∑ i, inc T i * v i j = m a * ∑ i ∈ T, v i j := by
      simp only [inc, ite_mul, zero_mul, sum_ite_mem, univ_inter, mul_sum]
    have hu : good u := by
      intro j
      have hh := sum_congr (s₁ := univ) rfl (fun i _ => congrArg (· * v i j) (bal i))
      simp only [add_mul, sum_add_distrib, mass, he, hm j] at hh
      exact Nat.add_right_cancel hh
    have hs : supp u ⊂ s := by
      constructor
      · intro i hi
        by_contra hi'
        have hB : i ∉ B := fun h => hi' (hb h)
        have hA : i ∉ A := fun h => hi' (ha h)
        exact hi' (by simpa [s, supp, u, inc, hA, hB] using hi)
      · intro h'
        obtain ⟨ha₁, ha₂⟩ := mem_sdiff.mp ha'
        have := h' (ha ha₁)
        simp [supp, u, inc, ha₁, ha₂] at this
    exact (Nat.not_le_of_lt (card_lt_card hs)) (hmin.le.trans (Nat.find_min' ex ⟨u, hu, rfl⟩))
  have small (A : ↥s.powerset) (j : J) : ∑ i ∈ A.val, v i j < 2 ^ n := by
    have hs := mem_powerset.mp A.property
    calc
      _ ≤ ∑ i ∈ A.val, m i * v i j := sum_le_sum fun i hi =>
        Nat.le_mul_of_pos_left _ (mem_filter.mp (hs hi)).2
      _ ≤ ∑ i, m i * v i j := sum_le_sum_of_subset (subset_univ _)
      _ < _ := by rw [hm]; exact bound j
  let f : ↥s.powerset → J → Fin (2 ^ n) := fun A j => ⟨_, small A j⟩
  have inj : Function.Injective f := by
    intro A B e
    have eq (j) := congrArg Fin.val (congrFun e j)
    have ha := mem_powerset.mp A.property
    have hb := mem_powerset.mp B.property
    exact Subtype.ext (Subset.antisymm (sub ha hb eq) (sub hb ha fun j => (eq j).symm))
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe, card_powerset, Fintype.card_fun, Fintype.card_fin, ← pow_mul,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hc
  refine ⟨s.toList.map fun i => (m i, i), by simpa, ?_, fun j => ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact (mem_filter.mp (mem_toList.mp hi : i ∈ s)).2
  · rw [List.map_map, ← List.sum_toFinset _ s.nodup_toList, toList_toFinset, ← hm j]
    exact sum_filter_of_ne fun i _ h => Nat.pos_of_ne_zero fun e => h (by simp [e])

/-! ### The certificate

A cell gives the scaled load, the number of copies per bin and the remaining demand
(including this row). A row records the remaining bins, the multiplicity of its pattern
and a cell per type. A certificate supplies a positive scale, the first and last rows and
the intervening rows. Comparing two shifted lists checks all adjacent pairs at once.
-/

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Item := (ℕ × ℕ) × ℕ
private abbrev Cell := ℕ × ℕ × ℕ
private abbrev Row := ℕ × ℕ × List Cell
private abbrev Cert := ℕ × Row × Row × List Row
private abbrev J (i : CuttingStockInstance) := Fin i.1.length

private def scaled (d : ℕ) (t : Item) (x : Cell) : Prop :=
  x.1 * t.1.2 = x.2.1 * t.1.1 * d

private def transfer (m : ℕ) (x y : Cell) : Prop := x.2.2 = m * x.2.1 + y.2.2

private def Step (i : CuttingStockInstance) (d : ℕ) (r s : Row) : Prop :=
  r.1 = r.2.1 + s.1 ∧ (r.2.2.map Prod.fst).sum ≤ d ∧
    List.Forall₂ (scaled d) i.1 r.2.2 ∧ List.Forall₂ (transfer r.2.1) r.2.2 s.2.2

private def Valid (i : CuttingStockInstance) (c : Cert) : Prop :=
  let r := c.2.1
  let z := c.2.2.1
  let rs := c.2.2.2
  WellFormed i ∧ 0 < c.1 ∧ r.1 = i.2 ∧ List.Forall₂ (fun t x => t.2 = x.2.2) i.1 r.2.2 ∧
    z.1 = 0 ∧ (∀ x ∈ z.2.2, x.2.2 = 0) ∧ List.Forall₂ (Step i c.1) (r :: rs) (rs ++ [z])

private theorem paired {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β)
    (p : α → β → Prop) : List.Forall₂ p (List.ofFn f) (List.ofFn g) ↔ ∀ j, p (f j) (g j) := by
  simp [List.forall₂_iff_get, List.get_eq_getElem, Fin.forall_iff]

private theorem pairedItems (i : CuttingStockInstance) (f : J i → Cell) (p : Item → Cell → Prop) :
    List.Forall₂ p i.1 (List.ofFn f) ↔ ∀ j, p (i.1.get j) (f j) := by
  simpa only [List.ofFn_get] using paired i.1.get f p

private theorem capacity {i : CuttingStockInstance} {d : ℕ} (hw : WellFormed i) (hd : 0 < d)
    (f : J i → Cell) (h : List.Forall₂ (scaled d) i.1 (List.ofFn f)) :
    ((List.ofFn f).map Prod.fst).sum ≤ d ↔ ∑ j, ((f j).2.1 : ℚ) * size i j ≤ 1 := by
  have e (j : J i) : ((f j).2.1 : ℚ) * size i j * d = (f j).1 := by
    have hp : (0 : ℚ) < (i.1.get j).1.2 := by exact_mod_cast (hw _ (List.get_mem i.1 j)).1
    have he := (pairedItems i f _).mp h j
    unfold scaled at he
    unfold size
    field_simp
    rw [mul_comm (f j).1] at he
    exact_mod_cast he.symm
  rw [List.map_ofFn, List.sum_ofFn, ← mul_le_mul_iff_left₀ (by exact_mod_cast hd : (0 : ℚ) < d),
    Finset.sum_mul, one_mul]
  simp only [e, Function.comp_apply]
  norm_cast

/-! ### Expanding the certificate back into bins -/

private theorem cellsOfLength {i : CuttingStockInstance} {l : List Cell}
    (h : i.1.length = l.length) :
    ∃ f : J i → Cell, l = List.ofFn f := by
  exact ⟨fun j => l.get (j.cast h), by
    apply List.ext_getElem <;> simp [h, List.get_eq_getElem]⟩

private def Realised (i : CuttingStockInstance) (r : Row) : Prop :=
  ∃ (f : J i → Cell) (l : List (J i → ℕ)), r.2.2 = List.ofFn f ∧ l.length = r.1 ∧
    (∀ p ∈ l, ∑ j, (p j : ℚ) * size i j ≤ 1) ∧ ∀ j, (l.map (· j)).sum = (f j).2.2

private theorem expand {i : CuttingStockInstance} {d : ℕ} (hw : WellFormed i) (hd : 0 < d)
    {r z : Row} (hz : z.1 = 0) (hz' : ∀ x ∈ z.2.2, x.2.2 = 0) {rs : List Row}
    (hc : List.Forall₂ (Step i d) (r :: rs) (rs ++ [z])) : Realised i r := by
  suffices addRow : ∀ a b, Step i d a b → Realised i b → Realised i a by
    induction rs generalizing r with
    | nil =>
      have hr := (List.forall₂_cons.mp hc).1
      obtain ⟨f, hf⟩ := cellsOfLength (i := i) (hr.2.2.1.length_eq.trans hr.2.2.2.length_eq)
      refine addRow _ _ hr ⟨f, [], hf, hz.symm, by simp, fun j => ?_⟩
      exact (hz' _ (by rw [hf]; exact List.mem_ofFn.mpr ⟨j, rfl⟩)).symm
    | cons a rs ih =>
      obtain ⟨ha, ht⟩ := List.forall₂_cons.mp hc
      exact addRow _ _ ha (ih ht)
  rintro a b ⟨hk, hl, hs, ht⟩ ⟨g, l, hg, hn, hp, hq⟩
  obtain ⟨f, hf⟩ := cellsOfLength (i := i) hs.length_eq
  rw [hf] at hl hs ht
  rw [hg] at ht
  let p := fun j => (f j).2.1
  refine ⟨f, List.replicate a.2.1 p ++ l, hf, by simp [hk, hn], ?_, fun j => ?_⟩
  · intro q hq'
    rcases List.mem_append.mp hq' with h | h
    · rw [(List.mem_replicate.mp h).2]; exact (capacity hw hd f hs).mp hl
    · exact hp _ h
  · simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      smul_eq_mul, hq]
    exact ((paired f g _).mp ht j).symm

private theorem sound {i : CuttingStockInstance} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ CuttingStockFeasible i := by
  obtain ⟨hw, hd, hk, ha, hz, hz', hc⟩ := h
  obtain ⟨f, l, hf, hn, hp, hq⟩ := expand hw hd hz hz' hc
  rw [hf] at ha
  have h : ∀ j, (l.map (· j)).sum = (i.1.get j).2 := fun j =>
    (hq j).trans ((pairedItems i f _).mp ha j).symm
  refine ⟨hw, ?_⟩
  suffices ∀ k : ℕ, l.length = k → ∃ p : Fin k → J i → ℕ,
      (∀ b, ∑ j, (p b j : ℚ) * size i j ≤ 1) ∧ ∀ j, ∑ b, p b j = (i.1.get j).2 from
    this _ (hn.trans hk)
  rintro _ rfl
  refine ⟨l.get, fun b => hp _ (l.get_mem b), fun j => ?_⟩
  rw [← List.sum_ofFn]
  change (List.ofFn ((fun p : J i → ℕ => p j) ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
  exact h j

/-! ### Building a short certificate -/

open NoWaitFlowShopMeanFlowTime (size_list)

private def rowBound (N : ℕ) := 4 * N + 2 + N * (2 * (5 * N + 2) + 1)

private theorem shortRow {n N k m : ℕ} (f : Fin n → Cell) (hn : n ≤ N) (hk : k < 2 ^ N)
    (hm : m ≤ k) (hf : ∀ j, (f j).1 < 2 ^ N ∧ (f j).2.1 < 2 ^ N ∧ (f j).2.2 < 2 ^ N) :
    (bitEncode (k, m, List.ofFn f)).length ≤ rowBound N := by
  have h := size_list (List.ofFn f) (5 * N + 2) fun a ha => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨hw, hc, hr⟩ := hf j
    change (delimit (bitEncode (f j).1) ++ bitEncode (f j).2).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.bitEncode_pair_nat_length]
    simp only [← Nat.size_le] at hw hc hr
    omega
  rw [List.length_ofFn] at h
  have hl := h.trans (Nat.mul_le_mul_right _ hn)
  have hm' := Nat.size_le.mpr (hm.trans_lt hk)
  have hk' := Nat.size_le.mpr hk
  change (delimit (bitEncode k) ++ (delimit (bitEncode m) ++ bitEncode (List.ofFn f))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, rowBound]
  omega

private theorem makeRows {i : CuttingStockInstance} {d N : ℕ} (hw : WellFormed i) (hd : 0 < d)
    (hd' : d < 2 ^ N) (hdiv : ∀ j : J i, (i.1.get j).1.2 ∣ d) (hn : i.1.length ≤ N)
    (c : Fin i.2 → J i → ℕ) (hcap : ∀ b, ∑ j, (c b j : ℚ) * size i j ≤ 1)
    (l : List (ℕ × Fin i.2)) (hp : ∀ p ∈ l, 0 < p.1) (hk : (l.map Prod.fst).sum < 2 ^ N)
    (ha : ∀ j, (l.map fun p => p.1 * c p.2 j).sum < 2 ^ N) :
    ∃ (r z : Row) (rs : List Row) (f : J i → Cell),
      r.1 = (l.map Prod.fst).sum ∧ r.2.2 = List.ofFn f ∧
      (∀ j, (f j).2.2 = (l.map fun p => p.1 * c p.2 j).sum) ∧
      z.1 = 0 ∧ (∀ x ∈ z.2.2, x.2.2 = 0) ∧ List.Forall₂ (Step i d) (r :: rs) (rs ++ [z]) ∧
      rs.length = l.length ∧ ∀ s ∈ r :: z :: rs, (bitEncode s).length ≤ rowBound N := by
  induction l with
  | nil =>
    let f : J i → Cell := fun _ => (0, 0, 0)
    let z : Row := (0, 0, List.ofFn f)
    have hz : ∀ x ∈ z.2.2, x.2.2 = 0 := by simp [z, f]
    have hlen : (bitEncode z).length ≤ rowBound N :=
      shortRow f hn (by positivity) le_rfl (by simp [f, pow_pos])
    refine ⟨z, z, [], f, rfl, rfl, fun _ => rfl, rfl, hz, .cons ?_ .nil, rfl, ?_⟩
    · exact ⟨rfl, by simp [z, f],
        (pairedItems i f _).mpr (by simp [f, scaled]), (paired f f _).mpr (by simp [f, transfer])⟩
    · simpa using hlen
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons] at hk ha
    obtain ⟨hp, hp'⟩ := List.forall_mem_cons.mp hp
    obtain ⟨s, z, rs, g, hs, hg, hg', hz, hz', hstep, hl, hb⟩ :=
      ih hp' (by omega) (fun j => by specialize ha j; omega)
    let w := fun j => c p.2 j * (i.1.get j).1.1 * (d / (i.1.get j).1.2)
    let f := fun j => (w j, c p.2 j, p.1 * c p.2 j + (g j).2.2)
    let r : Row := (p.1 + s.1, p.1, List.ofFn f)
    have hw' : List.Forall₂ (scaled d) i.1 (List.ofFn f) := by
      apply (pairedItems i f _).mpr
      intro j
      simp only [scaled, f, w, mul_assoc, Nat.div_mul_cancel (hdiv j)]
    have hload := (capacity hw hd f hw').mpr (hcap p.2)
    have ht : Step i d r s := by
      refine ⟨rfl, hload, hw', ?_⟩
      rw [hg]
      exact (paired f g _).mpr fun j => rfl
    refine ⟨r, z, s :: rs, f, by simp [r, hs], rfl, fun j => by simp [f, hg'], hz, hz',
      .cons ht hstep, by simp [hl], List.forall_mem_cons.mpr ⟨?_, ?_⟩⟩
    · apply shortRow f hn (by rwa [hs]) (Nat.le_add_right _ _)
      intro j
      have hwj := List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst)
        (show f j ∈ List.ofFn f from List.mem_ofFn.mpr ⟨j, rfl⟩))
      have ha' := ha j
      have hcount := Nat.le_mul_of_pos_left (c p.2 j) hp
      exact ⟨(hwj.trans hload).trans_lt hd', by dsimp [f]; omega, by simpa [f, hg'] using ha'⟩
    · simpa only [List.forall_mem_cons, and_left_comm] using hb

/-- A decoded denominator and demand share the bit budget of their item record, even
when their binary payloads are not canonical. -/
private theorem inputBounds {x : List Bool} {i : CuttingStockInstance} (hx : bitDecode x = some i) :
    i.2 < 2 ^ (x.length + 1) ∧ ∀ j : J i,
      (i.1.get j).1.2 < 2 ^ (x.length + 1) ∧ (i.1.get j).2 < 2 ^ (x.length + 1) := by
  open Cslib.Complexity.FramedCNF in
    have natWidth (b : List Bool) (n : ℕ) (h : bitDecode b = some n) : n.size ≤ b.length + 1 := by
      simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
        Option.some.inj h] using length_normalizeNat_le b
  obtain ⟨ht, hk⟩ := decode_pair_fields hx
  have hb := length_frames x
  refine ⟨Nat.size_le.mp (by have := natWidth _ _ hk; omega), fun j => ?_⟩
  let cost := fun t : Item => t.1.2.size + t.2.size
  have h : (i.1.map cost).sum ≤ (firstFrame x).length := by
    apply sum_le_of_decode cost _ ht
    rintro b ⟨⟨a, d⟩, k⟩ h
    obtain ⟨u, r, rfl, hu, hr⟩ := decoded_pair_parts h
    obtain ⟨v, s, rfl, _, hs⟩ := decoded_pair_parts hu
    have h₁ := natWidth r k hr
    have h₂ := natWidth s d hs
    simp only [List.length_append, length_delimit, cost]
    omega
  have h' := (List.le_sum_of_mem (List.mem_map_of_mem (f := cost) (List.get_mem i.1 j))).trans h
  unfold cost at h'
  rw [← Nat.size_le, ← Nat.size_le]
  omega

private noncomputable def budget : Polynomial ℕ :=
  let N := (Polynomial.X + 1) * (Polynomial.X + 1) + 1
  let R := 4 * N + 2 + N * (2 * (5 * N + 2) + 1)
  2 * N + 4 * R + 3 + N * (2 * R + 1)

private theorem complete {x : List Bool} {i : CuttingStockInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : CuttingStockFeasible i) :
    ∃ c : Cert, Valid i c ∧ (bitEncode c).length ≤ budget.eval x.length := by
  obtain ⟨c, hc, ha⟩ := hf
  obtain ⟨hk, h⟩ := inputBounds hx
  let n := x.length + 1
  let N := n * n + 1
  have hlen := decoded_fst_list_length_le hx
  have hn : n ≤ N := by dsimp [N, n]; nlinarith
  let v := fun (b : Fin i.2) (j : Option (J i)) => j.elim 1 (c b)
  have hb (j) : ∑ b, v b j < 2 ^ n := by
    cases j with
    | none => simpa [v] using hk
    | some j => simpa [v, ha j] using (h j).2
  obtain ⟨l, hl, hp, hs⟩ := compress v n hb
  have hbins : (l.map Prod.fst).sum = i.2 := by simpa [v] using hs none
  have hitems (j) : (l.map fun p => p.1 * c p.2 j).sum = (i.1.get j).2 :=
    (hs (some j)).trans (ha j)
  let den := fun j : J i => (i.1.get j).1.2
  let d := ∏ j, den j
  have hd : 0 < d := Finset.prod_pos fun j _ => (hw _ (i.1.get_mem j)).1
  have hd' : d < 2 ^ N := calc
    d ≤ ∏ _ : J i, 2 ^ n := Finset.prod_le_prod fun j _ => (h j).1.le
    _ = 2 ^ (n * i.1.length) := by simp [J, pow_mul]
    _ < 2 ^ N := pow_lt_pow_right₀ (by decide) (Nat.lt_succ_of_le (Nat.mul_le_mul_left _
      (show i.1.length ≤ n by unfold n; omega)))
  have hpow : 2 ^ n ≤ (2 : ℕ) ^ N := Nat.pow_le_pow_right (by decide) hn
  obtain ⟨r, z, rs, f, hr, he, he', hz, hz', ht, hrs, hsize⟩ :=
    makeRows hw hd hd' (fun j => Finset.dvd_prod_of_mem den (Finset.mem_univ j))
      (by unfold n at hn; omega) c hc l hp (by rw [hbins]; exact hk.trans_le hpow)
      (fun j => by rw [hitems]; exact (h j).2.trans_le hpow)
  refine ⟨(d, r, z, rs), ⟨hw, hd, hr.trans hbins, ?_, hz, hz', ht⟩, ?_⟩
  · rw [he]
    exact (pairedItems i f _).mpr fun j => ((he' j).trans (hitems j)).symm
  · have hcount : rs.length ≤ N := by
      rw [hrs]
      simp only [Fintype.card_option, J, Fintype.card_fin] at hl
      exact hl.trans ((Nat.mul_le_mul_left n (Nat.succ_le_succ hlen)).trans (Nat.le_succ _))
    obtain ⟨hr, hz, htail⟩ := (by simpa only [List.forall_mem_cons] using hsize :
      (bitEncode r).length ≤ rowBound N ∧ (bitEncode z).length ≤ rowBound N ∧
      ∀ a ∈ rs, (bitEncode a).length ≤ rowBound N)
    have hb' := (size_list rs _ htail).trans (Nat.mul_le_mul_right _ hcount)
    have hd'' := Nat.size_le.mpr hd'
    change (delimit (bitEncode d) ++ (delimit (bitEncode r) ++ (delimit (bitEncode z) ++
      bitEncode rs))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have eval : budget.eval x.length = 2 * N + 4 * rowBound N + 3 + N * (2 * rowBound N + 1) := by
      simp [budget, N, n, rowBound]
    rw [eval]
    omega

/-! ### The verifier on binary strings -/

open Cslib.Complexity.PolynomialEncoding StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw polyDecode polyEncode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open InternalMacroDataCompressionFixedPointerCost (decoded_append all2_iff)

private abbrev Bits := List Bool

private def total (b : Bits) : Bits :=
  encodeNat ((((bitDecode (α := List Cell) b).getD []).map Prod.fst).sum)

private theorem cellsDecodable : PolyDecodable (List Cell) :=
  polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))

-- Project the first field in every frame. The target of the PARTITION reduction then
-- gives the sum in binary. No canonicality assumption on the cell fields is needed.
private theorem polyTotal : IsPolyTime total := by
  have hs : ∃ (step : Option Bool → Bool → Option Bool × Bits) (finish : Option Bool → Bits),
      scan step finish (some false) = firstFrame := by unfold firstFrame; exact ⟨_, _, rfl⟩
  obtain ⟨step, finish, hs⟩ := hs
  have hp := ((polyFrameMap step finish (some false)).comp
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame
  have hi : IsPolyTime (fun b : Bits => b) := polyDecode polyEncode
  convert polyIte (cellsDecodable _ hi) hp (polyConst []) using 2 with b
  cases h : bitDecode (α := List Cell) b with
  | none => simp [total, h]; rfl
  | some l =>
    have he : bitDecode (α := List ℕ) (frameMap step finish (some false) b) =
        some (l.map Prod.fst) := by
      obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
      rw [blocks_decode_sound hb, frameMap_frames, hs]
      have hf := List.mapM_eq_some_iff_forall₂.mp hm
      clear h hb hm
      induction hf with
      | nil => rfl
      | cons hc _ ih =>
        simp only [List.map_cons, List.flatten_cons, decode_list_delimit,
          (decode_pair_fields hc).1, ih, Option.bind_some, Option.map_some]
    simp [total, h, Function.comp_def, Partition.reduceToSubsetSum, he,
      Cslib.Complexity.Karp.encodeSS]

private def wfB (_ t : Bits) : Bool :=
  let a := firstFrame (firstFrame t)
  let b := afterFrame (firstFrame t)
  decide (0 < decodeNat b) && !decide (decodeNat b < decodeNat a)

private def startB (_ t x : Bits) : Bool :=
  decide (decodeNat (afterFrame t) = decodeNat (afterFrame (afterFrame x)))

private def endB (_ x : Bits) : Bool := decide (decodeNat (afterFrame (afterFrame x)) = 0)

private def scaleB (d t x : Bits) : Bool :=
  decide (decodeNat (firstFrame x) * decodeNat (afterFrame (firstFrame t)) =
    decodeNat (firstFrame (afterFrame x)) * decodeNat (firstFrame (firstFrame t)) * decodeNat d)

private def transferB (m x y : Bits) : Bool :=
  decide (decodeNat (afterFrame (afterFrame x)) =
    decodeNat m * decodeNat (firstFrame (afterFrame x)) + decodeNat (afterFrame (afterFrame y)))

private def stepB (ctx r s : Bits) : Bool :=
  let d := firstFrame ctx
  let m := firstFrame (afterFrame r)
  let xs := afterFrame (afterFrame r)
  decide (decodeNat (firstFrame r) = decodeNat m + decodeNat (firstFrame s)) &&
    !decide (decodeNat d < decodeNat (total xs)) && all2 scaleB d (afterFrame ctx) xs &&
    all2 transferB m xs (afterFrame (afterFrame s))

private def verify (p : Bits × Bits) : Bool :=
  let ts := firstFrame p.1
  let d := firstFrame p.2
  let r := firstFrame (afterFrame p.2)
  let z := firstFrame (afterFrame (afterFrame p.2))
  let rs := afterFrame (afterFrame (afterFrame p.2))
  (bitDecode (α := CuttingStockInstance) p.1).isSome && (bitDecode (α := Cert) p.2).isSome &&
    allF wfB [] ts && decide (0 < decodeNat d) &&
    decide (decodeNat (firstFrame r) = decodeNat (afterFrame p.1)) &&
    all2 startB [] ts (afterFrame (afterFrame r)) && decide (decodeNat (firstFrame z) = 0) &&
    allF endB [] (afterFrame (afterFrame z)) &&
    all2 stepB (delimit d ++ ts) (delimit r ++ rs) (rs ++ delimit z)

private theorem stepB_iff {i : CuttingStockInstance} {d ts a b : Bits} {r s : Row}
    (hi : bitDecode ts = some i.1) (hr : bitDecode a = some r) (hs : bitDecode b = some s) :
    stepB (delimit d ++ ts) a b = true ↔ Step i (decodeNat d) r s := by
  obtain ⟨hk, h⟩ := decode_pair_fields hr
  obtain ⟨hk', h'⟩ := decode_pair_fields hs
  obtain ⟨hm, hx⟩ := decode_pair_fields h
  have hy := (decode_pair_fields h').2
  have hscale : all2 scaleB d ts (afterFrame (afterFrame a)) = true ↔
      List.Forall₂ (scaled (decodeNat d)) i.1 r.2.2 := by
    refine all2_iff hi hx _ fun t x u v ht hv => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (decode_pair_fields ht).1
    obtain ⟨h₃, h₄⟩ := decode_pair_fields hv
    simp only [scaleB, scaled, decide_eq_true_eq, Option.some.inj h₁, Option.some.inj h₂,
      Option.some.inj h₃, Option.some.inj (decode_pair_fields h₄).1]
  have htr : all2 transferB (firstFrame (afterFrame a)) (afterFrame (afterFrame a))
      (afterFrame (afterFrame b)) = true ↔ List.Forall₂ (transfer r.2.1) r.2.2 s.2.2 := by
    refine all2_iff hx hy _ fun x y u v hu hv => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (decode_pair_fields hu).2
    have h₃ := (decode_pair_fields (decode_pair_fields hv).2).2
    simp only [transferB, transfer, decide_eq_true_eq, Option.some.inj h₁, Option.some.inj h₂,
      Option.some.inj h₃, Option.some.inj hm]
  simp [stepB, Step, total, hx, Option.some.inj hk, Option.some.inj hk', Option.some.inj hm,
    hscale, htr, and_assoc]

private theorem verify_iff {i : CuttingStockInstance} {c : Cert} {x w : Bits}
    (hi : bitDecode x = some i) (hc : bitDecode w = some c) :
    verify (x, w) = true ↔ Valid i c := by
  obtain ⟨ht, hk⟩ := decode_pair_fields hi
  obtain ⟨hd, h⟩ := decode_pair_fields hc
  obtain ⟨hr, h'⟩ := decode_pair_fields h
  obtain ⟨hz, hrs⟩ := decode_pair_fields h'
  obtain ⟨hrk, hr'⟩ := decode_pair_fields hr
  obtain ⟨hzk, hz'⟩ := decode_pair_fields hz
  have hwf : allF wfB [] (firstFrame x) =
      i.1.all (fun t => decide (0 < t.1.2 ∧ t.1.1 ≤ t.1.2)) := by
    refine allF_decode ht fun b t h => ?_
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (decode_pair_fields h).1
    rw [Bool.eq_iff_iff]
    simp [wfB, Option.some.inj h₁, Option.some.inj h₂]
  have hstart := all2_iff (P := startB) (c := []) ht (decode_pair_fields hr').2
    (fun t y => t.2 = y.2.2) fun _ _ _ _ hu hv => by
      simp only [startB, decide_eq_true_eq, Option.some.inj (decode_pair_fields hu).2,
        Option.some.inj (decode_pair_fields (decode_pair_fields hv).2).2]
  have hend := allF_decode (P := endB) (c := []) (Q := fun y => decide (y.2.2 = 0))
    (decode_pair_fields hz').2 fun _ _ hu => by
      simp only [endB, Option.some.inj (decode_pair_fields (decode_pair_fields hu).2).2]
  have single {a : Bits} {v : Row} (ha : bitDecode a = some v) :
      bitDecode (delimit a) = some [v] := by
    simpa using (show bitDecode (delimit a ++ []) = some [v] by rw [decode_list_delimit, ha]; rfl)
  have hsteps := all2_iff (P := stepB) (c := delimit (firstFrame w) ++ firstFrame x)
    (decoded_append (single hr) hrs) (decoded_append hrs (single hz)) (Step i c.1)
    fun _ _ _ _ ha hb => by rw [← Option.some.inj hd]; exact stepB_iff ht ha hb
  simp only [List.singleton_append] at hsteps
  simp [verify, Valid, WellFormed, hi, hc, hwf, hstart, hend, hsteps, Option.some.inj hk,
    Option.some.inj hd, Option.some.inj hrk, Option.some.inj hzk, and_assoc]

/-! ### Polynomial running time -/

private theorem polyScale : IsPolyTime fun b =>
    scaleB (firstFrame b) (firstFrame (afterFrame b)) (afterFrame (afterFrame b)) := by
  have t := polyAfterFrame.comp polyFirstFrame
  have x := polyAfterFrame.comp polyAfterFrame
  have hl := polyEncodeMul (x.comp polyFirstFrame) ((t.comp polyFirstFrame).comp polyAfterFrame)
  have hr := polyEncodeMul ((x.comp polyAfterFrame).comp polyFirstFrame)
    ((t.comp polyFirstFrame).comp polyFirstFrame)
  simpa only [scaleB, Function.comp_def, decode_encodeNat] using
    polyNatEq hl (polyEncodeMul hr polyFirstFrame)

private theorem polyTransfer : IsPolyTime fun b =>
    transferB (firstFrame b) (firstFrame (afterFrame b)) (afterFrame (afterFrame b)) := by
  have x := (polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame
  have y := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hm := polyEncodeMul polyFirstFrame (x.comp polyFirstFrame)
  simpa only [transferB, Function.comp_def, decode_encodeNat] using
    polyNatEq (x.comp polyAfterFrame) (polyEncodeAdd hm (y.comp polyAfterFrame))

private theorem polyStep : IsPolyTime fun b =>
    stepB (firstFrame b) (firstFrame (afterFrame b)) (afterFrame (afterFrame b)) := by
  have r := polyAfterFrame.comp polyFirstFrame
  have s := polyAfterFrame.comp polyAfterFrame
  have d := polyFirstFrame.comp polyFirstFrame
  have m := (r.comp polyAfterFrame).comp polyFirstFrame
  have xs := (r.comp polyAfterFrame).comp polyAfterFrame
  have ys := (s.comp polyAfterFrame).comp polyAfterFrame
  have hk := polyNatEq (r.comp polyFirstFrame) (polyEncodeAdd m (s.comp polyFirstFrame))
  have hl := polyNotB (polyNatLt d (xs.comp polyTotal))
  have hw := polyAll2 (P := scaleB) polyScale d (polyFirstFrame.comp polyAfterFrame) xs
  have ht := polyAll2 (P := transferB) polyTransfer m xs ys
  simpa only [stepB, Function.comp_def, decode_encodeNat] using
    combine Bool.and (combine Bool.and (combine Bool.and hk hl) hw) ht

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have h₀ := polyConst []
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := a.comp hu
  have ts := x.comp f
  have d := w.comp f
  have r := (w.comp a).comp f
  have z := ((w.comp a).comp a).comp f
  have rs := ((w.comp a).comp a).comp a
  have hn := polyDecodable_nat
  have hi := polyDecodable_prod (polyDecodable_list (polyDecodable_prod
    (polyDecodable_prod hn hn) hn)) hn
  have hr := polyDecodable_prod hn (polyDecodable_prod hn cellsDecodable)
  have hc := polyDecodable_prod hn (polyDecodable_prod hr (polyDecodable_prod hr
    (polyDecodable_list hr)))
  have den := (a.comp f).comp a
  have hwf := polyAllF (P := wfB) (combine Bool.and (polyNatLt h₀ den)
    (polyNotB (polyNatLt den ((a.comp f).comp f)))) h₀ ts
  have hs := polyAll2 (P := startB) (polyNatEq den (((a.comp a).comp a).comp a)) h₀ ts
    ((r.comp a).comp a)
  have he := polyAllF (P := endB) (polyNatEq ((a.comp a).comp a) h₀) h₀ ((z.comp a).comp a)
  have ht := polyAll2 (P := stepB) polyStep (polyPack d ts) (polyPack r rs)
    (polyAppend rs (z.comp polyDelimit))
  have h₁ := combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) hwf
  have h₂ := combine Bool.and (combine Bool.and h₁ (polyNatLt h₀ d))
    (polyNatEq (r.comp f) (x.comp a))
  have h₃ := combine Bool.and (combine Bool.and h₂ hs) (polyNatEq (z.comp f) h₀)
  refine polyFromRaw (combine Bool.and (combine Bool.and h₃ he) ht) fun ⟨x, w⟩ => ?_
  have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-- **CUTTING STOCK belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cuttingStock_mem_NP :
    cuttingStockDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨budget, verify, polyVerify, fun x => ?_⟩
  cases hi : bitDecode (α := CuttingStockInstance) x with
  | none => simp [cuttingStockDec, hi, verify]
  | some i =>
    simp only [cuttingStockDec, hi, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hi hw hf
      exact ⟨bitEncode c, hl, (verify_iff hi (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, h⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [verify, hc] at h
      | some c => exact sound ((verify_iff hi hc).mp h)

end MetaMathlibExt.Complexity.NPComplete.CuttingStock
