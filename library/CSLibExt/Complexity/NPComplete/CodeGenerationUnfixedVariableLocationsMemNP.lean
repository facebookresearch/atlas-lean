/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocationsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.Interval.Finset.Nat

/-!
# CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS belongs to NP

The instance encodes the number of variables in binary. The certificate records the instruction
count, a list of reserved second bytes and its length, a slack value, and a table of rows.
Each row gives an instruction index, the locations of the instruction and its target, and a
distance witness.

Given the decoded instance and certificate, the verifier checks row coverage, pairwise consistency,
memory capacity and instruction spans. Each yes-instance has an accepted certificate of encoded
length at most $40(N + 1)^2$, where $N$ is the length of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := CodeGenerationUnfixedVariableLocationsInstance

/-! ### The certificate and the local consistency tests -/

-- Instruction count, reserved count, slack, reserved bytes, and rows. A row contains the
-- index, instruction location, target location, and distance witness.
private abbrev Cert := ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ)

private def refAt (i : Input) (k : ℕ) := i.2.1.getD k (0, 0)

private abbrev compatible (i : Input) (r s : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (r.1 < s.1 → r.2.1 < s.2.1) ∧
  (r.2.1 = s.2.2.1 ↔ (0, r.1) = refAt i s.1) ∧
  (r.2.2.1 = s.2.2.1 ↔ refAt i r.1 = refAt i s.1)

private abbrev rowOk (i : Input) (w : Cert) (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (r.1 + 1 = w.1 ∨ ∃ s ∈ w.2.2.2.2, r.1 + 1 = s.1) ∧
  (1 ≤ r.2.1 ∧ r.2.1 ≤ i.2.2.2) ∧ (1 ≤ r.2.2.1 ∧ r.2.2.1 ≤ i.2.2.2) ∧
  (∀ l ∈ w.2.2.2.1, ¬ r.2.1 = l ∧ ¬ r.2.2.1 = l) ∧
  ((r.2.2.2 < i.2.2.1 ∧ (r.2.1 + r.2.2.2 = r.2.2.1 ∨ r.2.2.1 + r.2.2.2 = r.2.1)) ∨
    ∃ l ∈ w.2.2.2.1, r.2.1 + 1 = l) ∧
  ∀ s ∈ w.2.2.2.2, compatible i r s

private abbrev valid (i : Input) (w : Cert) : Prop :=
  i.2.1.length = w.1 ∧ w.2.2.2.1.length = w.2.1 ∧
  w.1 + i.1 + w.2.1 + w.2.2.1 = i.2.2.2 ∧
  (∀ l ∈ w.2.2.2.1, l ≤ i.2.2.2) ∧
  (w.1 = 0 ∨ ∃ r ∈ w.2.2.2.2, r.1 = 0) ∧
  (∀ e ∈ i.2.1, (e.1 = 0 ∧ e.2 < w.1) ∨ (e.1 = 1 ∧ e.2 < i.1)) ∧
  0 < i.2.2.1 ∧ 0 < i.2.2.2 ∧ ∀ r ∈ w.2.2.2.2, rowOk i w r

private def verifyLayout (z : Input × Cert) : Bool := decide (valid z.1 z.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyVerifyLayout : PolyRaw verifyLayout := by
  unfold verifyLayout valid rowOk compatible refAt
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
    decide_implies, dite_eq_ite, decide_not, Bool.decide_iff_dist, Bool.beq_eq_decide_eq]
  fun_prop

/-! ### Extending the locations of the instructions and their targets -/

private abbrev Instr (i : Input) := Fin i.2.1.length
private abbrev Item (i : Input) := Instr i ⊕ Fin i.1

private def key {i : Input} : Item i → ℕ × ℕ
  | .inl k => (0, k.val)
  | .inr j => (1, j.val)

private theorem key_injective (i : Input) : Function.Injective (key (i := i)) := by
  rintro (a | a) (b | b) <;> simp [key, Fin.ext_iff]

private theorem targets {i : Input} (hw : WellFormed i) :
    ∃ t : Instr i → Item i, (∀ k, key (t k) = refAt i k.val) ∧
      ∀ f k, targetLocation i f k = f (t k) := by
  have h : ∀ k : Instr i, ∃ y : Item i, key y = refAt i k.val ∧
      ∀ f, targetLocation i f k = f y := by
    intro k
    unfold refAt
    rw [List.getD_eq_getElem _ _ k.isLt]
    rcases hw.1 _ (List.getElem_mem (l := i.2.1) k.isLt) with ⟨h, hj⟩ | ⟨h, hj⟩
    · exact ⟨.inl ⟨_, hj⟩, Prod.ext h.symm rfl, fun f => by simp [targetLocation, h, hj]⟩
    · exact ⟨.inr ⟨_, hj⟩, Prod.ext h.symm rfl, fun f => by simp [targetLocation, h, hj]⟩
  choose t ht he using h
  exact ⟨t, ht, fun f k => he k f⟩

-- Repeated occurrences of the same item must receive the same byte, and conversely.
private theorem extendLocations {α β ι : Type} [Fintype α] [Fintype β]
    (hcard : Fintype.card α ≤ Fintype.card β) (u : ι → α) (v : ι → β)
    (he : ∀ x y, v x = v y ↔ u x = u y) :
    ∃ f : α ↪ β, ∀ x, f (u x) = v x := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  let j : Set.range u → ι := fun z => z.property.choose
  have hj (z : Set.range u) : u (j z) = z.val := z.property.choose_spec
  have hv : Function.Injective (fun z => v (j z)) := by
    intro x y h
    exact Subtype.ext ((hj x).symm.trans (((he _ _).mp h).trans (hj y)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun z : Set.range u => g z.val)
    (fun z => v (j z)) (g.injective.comp Subtype.val_injective) hv
  refine ⟨g.trans σ.toEmbedding, fun x => ?_⟩
  exact (hσ ⟨u x, x, rfl⟩).trans ((he _ _).mpr (hj ⟨u x, x, rfl⟩))

private theorem sound {i : Input} {w : Cert} (h : valid i w) :
    WellFormed i ∧ CodeGenerationUnfixedVariableLocationsFeasible i := by
  classical
  obtain ⟨hn, hl, hsize, hmax, hstart, hg, hb, hm, hr⟩ := h
  have hw : WellFormed i := ⟨by simpa only [hn] using hg, hb, hm⟩
  obtain ⟨t, ht, htloc⟩ := targets hw
  -- Every index is reached, even if the rows are out of order.
  have covers : ∀ k < w.1, ∃ r ∈ w.2.2.2.2, r.1 = k := by
    intro k hk
    induction k with
    | zero => exact hstart.resolve_left (by omega)
    | succ k ih =>
      obtain ⟨r, hmem, he⟩ := ih (by omega)
      obtain ⟨s, hs, hs'⟩ := (hr r hmem).1.resolve_left (by omega)
      exact ⟨s, hs, by omega⟩
  -- Choose one row per instruction. The pairwise checks make the locations of the
  -- instructions and their targets a partial injection.
  choose a ha hk using fun k : Instr i => covers k.val (hn ▸ k.isLt)
  have ok (k : Instr i) := hr _ (ha k)
  let p (k : Instr i) := (a k).2.1
  let q (k : Instr i) := (a k).2.2.1
  have pair (k j : Instr i) : (k < j → p k < p j) ∧
      (p k = q j ↔ Sum.inl k = t j) ∧ (q k = q j ↔ t k = t j) := by
    have hpair := (ok k).2.2.2.2.2 _ (ha j)
    unfold compatible at hpair
    rw [hk k, hk j, ← ht k, ← ht j] at hpair
    have hkey : key (i := i) (.inl k) = key (t j) ↔ Sum.inl k = t j :=
      (key_injective i).eq_iff
    exact ⟨hpair.1, hpair.2.1.trans hkey,
      hpair.2.2.trans (key_injective i).eq_iff⟩
  have hmono : StrictMono p := fun k j hkj => (pair k j).1 hkj
  -- The instruction, variable and reserved byte counts plus slack equal the memory size.
  -- Removing the reserved second bytes leaves enough slots for every instruction and variable.
  let slots := Finset.Icc 1 i.2.2.2 \ w.2.2.2.1.toFinset
  have card : Fintype.card (Item i) ≤ Fintype.card ↥slots := by
    have bound := Finset.le_card_sdiff w.2.2.2.1.toFinset (Finset.Icc 1 i.2.2.2)
    rw [Nat.card_Icc] at bound
    have := w.2.2.2.1.toFinset_card_le
    simp only [Item, Instr, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, slots]
    omega
  have hp (k : Instr i) : p k ∈ slots := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (ok k).2.1, fun hmem => ?_⟩
    exact ((ok k).2.2.2.1 _ (List.mem_toFinset.mp hmem)).1 rfl
  have hq (k : Instr i) : q k ∈ slots := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr (ok k).2.2.1, fun hmem => ?_⟩
    exact ((ok k).2.2.2.1 _ (List.mem_toFinset.mp hmem)).2 rfl
  let u : Instr i ⊕ Instr i → Item i := Sum.elim Sum.inl t
  let v : Instr i ⊕ Instr i → ↥slots :=
    Sum.elim (fun k => ⟨p k, hp k⟩) (fun k => ⟨q k, hq k⟩)
  have he : ∀ x y, v x = v y ↔ u x = u y := by
    rintro (k | k) (j | j) <;> rw [Subtype.ext_iff]
    · change p k = p j ↔ (Sum.inl k : Item i) = Sum.inl j
      simp only [hmono.injective.eq_iff, Sum.inl.injEq]
    · exact (pair k j).2.1
    · exact eq_comm.trans ((pair j k).2.1.trans eq_comm)
    · exact (pair k j).2.2
  -- A permutation of the available slots extends the partial injection to all variables.
  obtain ⟨g, hloc⟩ := extendLocations card u v he
  let f : Item i → ℕ := fun x => (g x).val
  have hf (k : Instr i) : f (.inl k) = p k := congrArg Subtype.val (hloc (.inl k))
  have hft (k : Instr i) : targetLocation i f k = q k :=
    (htloc f k).trans (congrArg Subtype.val (hloc (.inr k)))
  refine ⟨hw, f, fun x => Finset.mem_Icc.mp (Finset.mem_sdiff.mp (g x).property).1,
    Subtype.val_injective.comp g.injective, fun k j hkj => ?_, fun k => ?_⟩
  · rw [hf, hf]
    exact hmono hkj
  rw [hf, hft]
  rcases (ok k).2.2.2.2.1 with ⟨hd, hd'⟩ | ⟨l, hl', heq⟩
  · left
    dsimp [p, q]
    omega
  · right
    change p k + 1 = l at heq
    rw [heq]
    refine ⟨hmax _ hl', ?_⟩
    rintro ⟨x, rfl⟩
    exact (Finset.mem_sdiff.mp (g x).property).2 (List.mem_toFinset.mpr hl')

/-! ### Producing a short certificate -/

private theorem certBound (i : Input) (n t s : ℕ) (ls : List ℕ) (rs : List (ℕ × ℕ × ℕ × ℕ))
    (hn : n = i.2.1.length) (hl : ls.length ≤ n) (hr : rs.length = n)
    (hc : n + i.1 + t + s = i.2.2.2) (hb : ∀ l ∈ ls, l ≤ i.2.2.2)
    (ha : ∀ r ∈ rs, r.1 ≤ i.2.2.2 ∧ r.2.1 ≤ i.2.2.2 ∧ r.2.2.1 ≤ i.2.2.2 ∧
      r.2.2.2 ≤ i.2.2.2) :
    (bitEncode (n, t, s, ls, rs)).length ≤ 40 * ((bitEncode i).length + 1) ^ 2 := by
  let N := (bitEncode i).length
  have hlen : n ≤ N := by
    rw [hn]
    exact (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hnum {a : ℕ} (h : a ≤ i.2.2.2) : (bitEncode a).length ≤ N :=
    (PolyRaw.length_encode_nat_mono h).trans ((PolyRaw.length_encode_snd_le i.2.2).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)))
  have hls := (PolyRaw.length_encode_list_le ls N fun l hl => hnum (hb l hl)).trans
    (Nat.mul_le_mul_right _ (hl.trans hlen))
  have hrs : (bitEncode rs).length ≤ N * (2 * (7 * N + 3) + 1) := by
    refine (PolyRaw.length_encode_list_le rs (7 * N + 3) ?_).trans
      (Nat.mul_le_mul_right _ (hr ▸ hlen))
    intro r h
    obtain ⟨a, b, c, d⟩ := ha r h
    simp only [PolyRaw.length_encode_prod]
    linarith only [hnum a, hnum b, hnum c, hnum d]
  have hns := hnum (show n ≤ i.2.2.2 by omega)
  have hts := hnum (show t ≤ i.2.2.2 by omega)
  have hss := hnum (show s ≤ i.2.2.2 by omega)
  change _ ≤ 40 * (N + 1) ^ 2
  simp only [PolyRaw.length_encode_prod]
  nlinarith only [hns, hts, hss, hls, hrs]

private theorem complete {i : Input}
    (hw : WellFormed i) (hf : CodeGenerationUnfixedVariableLocationsFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 40 * ((bitEncode i).length + 1) ^ 2 ∧ valid i w := by
  classical
  obtain ⟨f, bounds, inj, mono, span⟩ := hf
  obtain ⟨t, ht, htloc⟩ := targets hw
  let p (k : Instr i) := f (.inl k)
  let q (k : Instr i) := f (t k)
  let row (k : Instr i) : ℕ × ℕ × ℕ × ℕ := (k.val, p k, q k, ((p k : ℤ) - q k).natAbs)
  let bytes := Finset.univ.image (fun k : Instr i => p k + 1)
  let free := bytes.filter fun l => l ≤ i.2.2.2 ∧ l ∉ Set.range f
  have hfree (l : ℕ) (hl : l ∈ free.toList) : l ≤ i.2.2.2 ∧ l ∉ Set.range f :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hl)).2
  have hfew : free.card ≤ i.2.1.length := by
    calc
      free.card ≤ bytes.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Instr i)).card := Finset.card_image_le
      _ = i.2.1.length := by simp [Instr]
  have hcap : i.2.1.length + i.1 + free.card ≤ i.2.2.2 := by
    let used := Finset.univ.image f
    have hdis : Disjoint used free := by
      apply Finset.disjoint_left.mpr
      intro l hl hl'
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hl
      exact (Finset.mem_filter.mp hl').2.2 ⟨k, rfl⟩
    have sub : used ∪ free ⊆ Finset.Icc 1 i.2.2.2 := by
      intro l hl
      apply Finset.mem_Icc.mpr
      rcases Finset.mem_union.mp hl with h | h
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
        exact bounds k
      obtain ⟨hmem, hle, _⟩ := Finset.mem_filter.mp h
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨Nat.succ_pos _, hle⟩
    have := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint hdis, Nat.card_Icc] at this
    simpa [used, Finset.card_image_of_injective _ inj, Item, Instr] using this
  let s := i.2.2.2 - (i.2.1.length + i.1 + free.card)
  have hsum : i.2.1.length + i.1 + free.card + s = i.2.2.2 := Nat.add_sub_of_le hcap
  refine ⟨(i.2.1.length, free.card, s, free.toList, List.ofFn row), ?_, rfl,
    Finset.length_toList _, hsum, fun l hl => (hfree l hl).1, ?_, hw.1, hw.2.1, hw.2.2, ?_⟩
  · refine certBound i _ _ _ _ _ rfl (by simpa using hfew) List.length_ofFn hsum
      (fun l hl => (hfree l hl).1) ?_
    intro r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    have hp : p k ≤ i.2.2.2 := (bounds _).2
    have hq : q k ≤ i.2.2.2 := (bounds _).2
    dsimp only [row]
    exact ⟨by omega, hp, hq, by omega⟩
  · by_cases hz : i.2.1.length = 0
    · exact .inl hz
    · let k : Instr i := ⟨0, Nat.pos_of_ne_zero hz⟩
      exact .inr ⟨row k, List.mem_ofFn.mpr ⟨k, rfl⟩, rfl⟩
  · intro r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨?_, bounds _, bounds _, ?_, ?_, ?_⟩
    · by_cases hk : k.val + 1 = i.2.1.length
      · exact .inl hk
      let j : Instr i := ⟨k.val + 1, by omega⟩
      exact .inr ⟨row j, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
    · intro l hl
      exact ⟨fun he => (hfree l hl).2 ⟨.inl k, he⟩, fun he => (hfree l hl).2 ⟨t k, he⟩⟩
    · have hk := span k
      rw [htloc f k] at hk
      rcases hk with hd | hd
      · left
        refine ⟨hd, ?_⟩
        dsimp only [row]
        omega
      · exact .inr ⟨p k + 1, Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hd⟩), rfl⟩
    · intro r hr
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
      dsimp only [compatible, row, p, q]
      rw [← ht k, ← ht j]
      change _ ∧ (_ ↔ key (i := i) (.inl k) = key (t j)) ∧ _
      simp only [inj.eq_iff, (key_injective i).eq_iff, iff_self, and_true]
      exact mono k j

/-- **CODE GENERATION WITH UNFIXED VARIABLE LOCATIONS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem codeGenerationUnfixedVariableLocations_mem_NP :
    codeGenerationUnfixedVariableLocationsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  have cr := polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cp))
  have dr := polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dp))
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ CodeGenerationUnfixedVariableLocationsFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) cp))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) dp))
    (polyCanonical_prod cn (polyCanonical_prod cn
      (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cn) cr))))
    (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn) dr))))
    ?_ polyVerifyLayout ?_ (Polynomial.C 40 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [codeGenerationUnfixedVariableLocationsDec, hx]
  · intro i w h
    exact sound (i := i) (w := w) (of_decide_eq_true h)
  · rintro i ⟨hw, hf⟩
    obtain ⟨w, hlen, hok⟩ := complete hw hf
    exact ⟨w, decide_eq_true hok, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationUnfixedVariableLocations
