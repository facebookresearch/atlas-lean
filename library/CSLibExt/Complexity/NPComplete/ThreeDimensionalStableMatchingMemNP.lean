/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDimensionalStableMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.Fintype.EquivFin

/-!
# Three-dimensional stable matching belongs to NP

Two arrays give the second and third partners of each first agent. To bound the loops even
on malformed inputs, the certificate also supplies the lists of agent indices and rank indices.
Each index list must count up from zero to just below its bound, or be empty for bound zero.
Instead of multiplying binary numbers to check the size of a ranking, we check that each pair
occurs exactly once.

The polynomial-time checks below work on arbitrary decodable payloads, not just canonical
encodings. Each bounded quantifier runs a frame loop with the preceding variables as context.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop ListChecks
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod size_le_self)
open DecodedInputTests

private abbrev Bits := List Bool
private abbrev Row := List (ℕ × ℕ)
private abbrev Instance := ThreeDimensionalStableMatchingInstance

/-! ### Index lists -/

-- The count-up test requires a nonempty list. Include the empty range separately.
private theorem checksRange {α : Type} [enc : BitstringEncoding α] {f : α → List ℕ} {g : α → ℕ}
    (hf : Reads f) (hg : Reads g) : Checks fun x => f x = List.range (g x) := by
  have range (l : List ℕ) (n : ℕ) : l = List.range n ↔
      (l.length = 0 ∧ n = 0) ∨ isRange l n = true := by
    cases n <;> simp [isRange_eq_true_iff]
  simp only [range]
  refine ((Checks.lengthEq hf (Reads.const 0)).and (Checks.eq hg (Reads.const 0))).or ?_
  obtain ⟨r, hr, er⟩ := hf
  obtain ⟨k, hk, ek⟩ := hg
  exact ⟨_, polyIsRangeRaw hr hk, fun h => by rw [isRangeRaw_eq (er h) (ek h)]⟩

/-! ### Rankings and strict comparisons -/

private def rowOk (n m : ℕ) (u v : List ℕ) (r : Row) : Prop :=
  r.length = m ∧ (∀ p ∈ r, p.1 < n ∧ p.2 < n) ∧
    (∀ a ∈ u, ∀ b ∈ u, ∃ p ∈ r, p.1 = a ∧ p.2 = b) ∧
    ∀ j ∈ v, ∀ k ∈ v, r.getD j (0, 0) = r.getD k (0, 0) → j = k

private theorem rowOk_iff {n m : ℕ} {r : Row} :
    rowOk n m (List.range n) (List.range m) r ↔ r.length = m ∧ IsRanking n r := by
  simp only [rowOk, List.mem_range, IsRanking]
  constructor
  · rintro ⟨hl, hb, hc, hu⟩
    have hd : r.Nodup := by
      refine List.nodup_iff_injective_getElem.mpr fun j k hjk => Fin.ext ?_
      apply hu j (hl ▸ j.isLt) k (hl ▸ k.isLt)
      rw [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt]
      exact hjk
    refine ⟨hl, (List.perm_ext_iff_of_nodup hd (List.nodup_range.product List.nodup_range)).mpr ?_⟩
    rintro ⟨a, b⟩
    rw [List.mem_product, List.mem_range, List.mem_range]
    refine ⟨hb _, fun h => ?_⟩
    obtain ⟨⟨x, y⟩, hp, rfl, rfl⟩ := hc a h.1 b h.2
    exact hp
  · rintro ⟨rfl, hp⟩
    have hd := hp.nodup_iff.mpr (List.nodup_range.product List.nodup_range)
    refine ⟨rfl, fun p h => ?_, fun a ha b hb => ?_, fun j hj k hk => ?_⟩
    · obtain ⟨h₁, h₂⟩ := List.mem_product.mp (hp.mem_iff.mp h)
      exact ⟨List.mem_range.mp h₁, List.mem_range.mp h₂⟩
    · exact ⟨(a, b), hp.mem_iff.mpr (List.mem_product.mpr
        ⟨List.mem_range.mpr ha, List.mem_range.mpr hb⟩), rfl, rfl⟩
    · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
      exact hd.getElem_inj_iff.mp

-- Search for the two positions rather than computing the index of a pair.
private def earlier (v : List ℕ) (r : Row) (a b c d : ℕ) : Prop :=
  ∃ j ∈ v, ∃ k ∈ v, j < k ∧ r.getD j (0, 0) = (a, b) ∧ r.getD k (0, 0) = (c, d)

private theorem earlier_iff {n m : ℕ} {r : Row} (hr : r.length = m ∧ IsRanking n r)
    (a b c d : Fin n) : earlier (List.range m) r a b c d ↔ Prefers r (a, b) (c, d) := by
  obtain ⟨rfl, hp⟩ := hr
  unfold IsRanking at hp
  have hd := hp.nodup_iff.mpr (List.nodup_range.product List.nodup_range)
  have pos (x y : Fin n) : r.idxOf (x.val, y.val) < r.length :=
    List.idxOf_lt_length_iff.mpr (hp.mem_iff.mpr (List.mem_product.mpr
      ⟨List.mem_range.mpr x.isLt, List.mem_range.mpr y.isLt⟩))
  simp only [earlier, List.mem_range, Prefers]
  constructor
  · rintro ⟨j, hj, k, hk, hjk, he, hf⟩
    rw [List.getD_eq_getElem _ _ hj] at he
    rw [List.getD_eq_getElem _ _ hk] at hf
    rw [← he, ← hf, hd.idxOf_getElem j hj, hd.idxOf_getElem k hk]
    exact hjk
  · intro h
    refine ⟨_, pos a b, _, pos c d, h, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (pos a b), List.getElem_idxOf]
    · rw [List.getD_eq_getElem _ _ (pos c d), List.getElem_idxOf]

/-! ### Matching and stability -/

private def partnerOk (n : ℕ) (u f : List ℕ) : Prop :=
  f.length = n ∧ (∀ a ∈ u, f.getD a 0 < n) ∧
    ∀ a ∈ u, ∀ b ∈ u, f.getD a 0 = f.getD b 0 → a = b

private theorem partner_equiv {n : ℕ} {f : List ℕ} (h : partnerOk n (List.range n) f) :
    ∃ e : Fin n ≃ Fin n, ∀ a : Fin n, f.getD a 0 = e a := by
  simp only [partnerOk, List.mem_range] at h
  let g : Fin n → Fin n := fun a => ⟨f.getD a 0, h.2.1 _ a.isLt⟩
  have hi : Function.Injective g := fun a b he =>
    Fin.ext (h.2.2 a a.isLt b b.isLt (congrArg Fin.val he))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi), fun _ => rfl⟩

private def partners {n : ℕ} (e : Fin n ≃ Fin n) : List ℕ := List.ofFn fun i => (e i).val

private theorem partners_get {n : ℕ} (e : Fin n ≃ Fin n) (a : Fin n) :
    (partners e).getD a 0 = e a := by
  simp [partners, List.getD_eq_getElem?_getD]

private theorem partners_ok {n : ℕ} (e : Fin n ≃ Fin n) :
    partnerOk n (List.range n) (partners e) := by
  simp only [partnerOk, List.mem_range]
  refine ⟨by simp [partners], fun a ha => ?_, fun a ha b hb he => ?_⟩
  · rw [partners_get e ⟨a, ha⟩]
    exact (e _).isLt
  · rw [partners_get e ⟨a, ha⟩, partners_get e ⟨b, hb⟩] at he
    exact congrArg Fin.val (e.injective (Fin.ext he))

-- Enumerating the families of the second and third agents avoids inverse lookups:
-- the candidate triple is (a, f[b], g[d]), not (a, b, d).
private def blocks (i : Instance) (v f g : List ℕ) (a b d : ℕ) : Prop :=
  earlier v (i.2.1.getD a []) (f.getD b 0) (g.getD d 0) (f.getD a 0) (g.getD a 0) ∧
  earlier v (i.2.2.1.getD (f.getD b 0) []) a (g.getD d 0) b (g.getD b 0) ∧
  earlier v (i.2.2.2.getD (g.getD d 0) []) a (f.getD b 0) d (f.getD d 0)

private def rowsOk (i : Instance) (m : ℕ) (u v : List ℕ) : Prop :=
  i.2.1.length = i.1 ∧ i.2.2.1.length = i.1 ∧ i.2.2.2.length = i.1 ∧
    (∀ r ∈ i.2.1, rowOk i.1 m u v r) ∧ (∀ r ∈ i.2.2.1, rowOk i.1 m u v r) ∧
    ∀ r ∈ i.2.2.2, rowOk i.1 m u v r

private theorem rowsOk_iff {i : Instance} {m : ℕ} :
    rowsOk i m (List.range i.1) (List.range m) ↔
      WellFormed i ∧ (i.1 ≠ 0 → m = i.1 * i.1) := by
  have hlen : ((List.range i.1).product (List.range i.1)).length = i.1 * i.1 :=
    (List.length_product (List.range i.1) (List.range i.1)).trans (by simp)
  simp only [rowsOk, rowOk_iff, WellFormed]
  constructor
  · rintro ⟨h₁, h₂, h₃, ha, hb, hd⟩
    refine ⟨⟨h₁, h₂, h₃, fun r h => (ha r h).2, fun r h => (hb r h).2,
      fun r h => (hd r h).2⟩, fun hn => ?_⟩
    have h0 : 0 < i.2.1.length := h₁.symm ▸ Nat.pos_of_ne_zero hn
    obtain ⟨hl, hp⟩ := ha _ (List.getElem_mem h0)
    unfold IsRanking at hp
    rw [← hl, hp.length_eq, hlen]
  · rintro ⟨⟨h₁, h₂, h₃, ha, hb, hd⟩, hm⟩
    have aux {rs : List Row} (hl : rs.length = i.1) (h : ∀ r ∈ rs, IsRanking i.1 r)
        (r : Row) (hr : r ∈ rs) : r.length = m ∧ IsRanking i.1 r := by
      have hn : i.1 ≠ 0 := by rw [← hl]; exact (List.length_pos_of_mem hr).ne'
      have hp := h r hr
      refine ⟨?_, hp⟩
      unfold IsRanking at hp
      rw [hp.length_eq, hlen, hm hn]
    exact ⟨h₁, h₂, h₃, aux h₁ ha, aux h₂ hb, aux h₃ hd⟩

private theorem blocks_iff {i : Instance} {m : ℕ} {f g : List ℕ}
    (hr : rowsOk i m (List.range i.1) (List.range m)) {μ ν : Fin i.1 ≃ Fin i.1}
    (hf : ∀ a : Fin i.1, f.getD a 0 = μ a) (hg : ∀ a : Fin i.1, g.getD a 0 = ν a)
    (a b d : Fin i.1) : blocks i (List.range m) f g a b d ↔
      IsUnstableTriple i μ ν a (μ b) (ν d) := by
  obtain ⟨h₁, h₂, h₃, ha, hb, hd⟩ := hr
  have aux {rs : List Row} (hl : rs.length = i.1)
      (h : ∀ r ∈ rs, rowOk i.1 m (List.range i.1) (List.range m) r) (j : Fin i.1) :
      (rs.getD j []).length = m ∧ IsRanking i.1 (rs.getD j []) := by
    have hj : j.val < rs.length := hl.symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact rowOk_iff.mp (h _ (List.getElem_mem hj))
  simp only [blocks, hf, hg, IsUnstableTriple, Equiv.symm_apply_apply]
  rw [earlier_iff (aux h₁ ha a) (μ b) (ν d) (μ a) (ν a),
    earlier_iff (aux h₂ hb (μ b)) a (ν d) b (ν b), earlier_iff (aux h₃ hd (ν d)) a (μ b) d (μ d)]

private abbrev Certificate := ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private def valid (i : Instance) (m : ℕ) (u v f g : List ℕ) : Prop :=
  u = List.range i.1 ∧ v = List.range m ∧ rowsOk i m u v ∧ partnerOk i.1 u f ∧
    partnerOk i.1 u g ∧ ∀ a ∈ u, ∀ b ∈ u, ∀ d ∈ u, ¬ blocks i v f g a b d

private def accepts (q : Instance × Certificate) : Prop :=
  valid q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2

private theorem sound {i : Instance} {w : Certificate} (h : accepts (i, w)) :
    WellFormed i ∧ ThreeDimensionalStableMatchingFeasible i := by
  obtain ⟨m, u, v, f, g⟩ := w
  simp only [accepts, valid] at h
  obtain ⟨rfl, rfl, hr, hf, hg, hs⟩ := h
  obtain ⟨μ, hμ⟩ := partner_equiv hf
  obtain ⟨ν, hν⟩ := partner_equiv hg
  refine ⟨(rowsOk_iff.mp hr).1, μ, ν, fun a b d => ?_⟩
  obtain ⟨b, rfl⟩ := μ.surjective b
  obtain ⟨d, rfl⟩ := ν.surjective d
  exact fun ht => hs a (List.mem_range.mpr a.isLt) b (List.mem_range.mpr b.isLt)
    d (List.mem_range.mpr d.isLt) ((blocks_iff hr hμ hν a b d).mpr ht)

private def witness {n : ℕ} (μ ν : Fin n ≃ Fin n) : Certificate :=
  (n * n, List.range n, List.range (n * n), partners μ, partners ν)

private theorem complete {i : Instance} (hw : WellFormed i) {μ ν : Fin i.1 ≃ Fin i.1}
    (hs : ∀ a b d : Fin i.1, ¬ IsUnstableTriple i μ ν a b d) : accepts (i, witness μ ν) := by
  have hr : rowsOk i (i.1 * i.1) (List.range i.1) (List.range (i.1 * i.1)) :=
    rowsOk_iff.mpr ⟨hw, fun _ => rfl⟩
  refine ⟨rfl, rfl, hr, partners_ok μ, partners_ok ν, fun a ha b hb d hd ht => ?_⟩
  exact hs _ _ _ ((blocks_iff hr (partners_get μ) (partners_get ν) ⟨a, List.mem_range.mp ha⟩
    ⟨b, List.mem_range.mp hb⟩ ⟨d, List.mem_range.mp hd⟩).mp ht)

/-! ### The polynomial-time verifier -/

private theorem checksAccepts : Checks accepts := by
  unfold accepts valid rowsOk rowOk partnerOk blocks earlier
  simp only [Prod.ext_iff]
  repeat' first
    | apply Checks.and
    | apply Checks.all
    | apply Checks.any
    | apply Checks.not
    | apply Checks.imp
    | apply checksRange
    | apply Checks.lengthEq
    | apply Checks.eq
    | apply Checks.lt
    | exact Reads.self
    | apply Reads.fst
    | apply Reads.snd
    | apply Decoded.Reads.getD

-- The boundary tests exercise the decoded predicate on raw bit strings.
open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  match bitDecode (α := Instance) q.1, bitDecode (α := Certificate) q.2 with
  | some i, some w => decide (accepts (i, w))
  | _, _ => false

/-! ### Certificate size and membership -/

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i) (hw : WellFormed i)
    (μ ν : Fin i.1 ≃ Fin i.1) :
    (bitEncode (witness μ ν)).length ≤
      2 * (x.length * x.length) + 4 + 5 * (x.length * (2 * x.length + 1)) +
        2 * (x.length * x.length * (2 * (x.length * x.length) + 1)) := by
  have hn : i.1 ≤ x.length := hw.1 ▸ decoded_middle_list_length_le hx
  have hm := Nat.mul_self_le_mul_self hn
  have hs : (i.1 * i.1).size ≤ x.length * x.length :=
    (size_le_self _).trans hm
  have rangeBound {m k : ℕ} (h : m ≤ k) := bounded_nat_list_encode_length_le (List.range m) k
    (by simpa using h) (fun _ ha => (List.mem_range.mp ha).trans_le h)
  have arrayBound (e : Fin i.1 ≃ Fin i.1) := bounded_nat_list_encode_length_le (partners e) x.length
    (by simpa [partners] using hn) (fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_iff_getElem.mp ha
      simp only [partners, List.getElem_ofFn]
      exact (e _).isLt.trans_le hn)
  have h₁ := rangeBound hn
  have h₂ := rangeBound hm
  have h₃ := arrayBound μ
  have h₄ := arrayBound ν
  simp only [witness, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **THREE-DIMENSIONAL STABLE MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeDimensionalStableMatching_mem_NP :
    threeDimensionalStableMatchingDec ∈ Cslib.Complexity.NP := by
  let z : Polynomial ℕ := Polynomial.X
  let q := z * z
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have ht := polyDecodable_list (polyDecodable_list (polyDecodable_prod hn hn))
  have hi : PolyDecodable Instance :=
    polyDecodable_prod hn (polyDecodable_prod ht (polyDecodable_prod ht ht))
  have hc : PolyDecodable Certificate := polyDecodable_prod hn
    (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod hl hl)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ ThreeDimensionalStableMatchingFeasible i)
    (check := fun i w => accepts (i, w)) hi hc
    (2 * q + 4 + 5 * (z * (2 * z + 1)) + 2 * (q * (2 * q + 1))) (fun x => ?_)
    checksAccepts (fun _ _ h => sound h) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [threeDimensionalStableMatchingDec, hx]
  · obtain ⟨hw, μ, ν, hs⟩ := h
    exact ⟨witness μ ν, complete hw hs, by simpa [q, z] using short hx hw μ ν⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalStableMatching
