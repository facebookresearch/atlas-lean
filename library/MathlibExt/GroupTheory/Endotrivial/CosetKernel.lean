/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.FixedBlocks
public import MathlibExt.GroupTheory.Endotrivial.SylowTransport

/-!
# Transport weights on pairs of cosets

For a nontrivial subgroup `S` of a finite group, take unit weights in a field
that compose on transports of nontrivial subgroups of `S` and are one on `S`.
On a pair of left cosets with a common nontrivial stabilizer, transport from the
second coset to the first. Changing representatives composes this transport
with elements of `S`, so the weight is unchanged. On free pairs use one.
-/

@[expose] public section

namespace Endotrivial

local notation:73 g:74 " ◃ " D:73 => Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj g)) D
local notation:max "N " D:max => Subgroup.normalizer (SetLike.coe (D : Subgroup _))

variable {G k : Type*} [Group G] [Finite G] [Field k] {S D : Subgroup G} {w : G → kˣ}

omit [Finite G] in
private theorem fixed_conj {a : G}
    (ha : (a : G ⧸ S) ∈ MulAction.fixedPoints D (G ⧸ S)) : a⁻¹ ◃ D ≤ S := by
  rintro _ ⟨g, hg, rfl⟩
  have he : (a : G ⧸ S) = ↑(g * a) := (ha ⟨g, hg⟩).symm
  change a⁻¹ * g * (a⁻¹)⁻¹ ∈ S
  rw [inv_inv, mul_assoc]
  exact QuotientGroup.eq.mp he

private theorem coset_compose (hm : TransportLaw S 1 w) (hd : D ≠ ⊥) {a b c : G}
    (ha : (a : G ⧸ S) ∈ MulAction.fixedPoints D (G ⧸ S))
    (hb : (b : G ⧸ S) ∈ MulAction.fixedPoints D (G ⧸ S))
    (hc : (c : G ⧸ S) ∈ MulAction.fixedPoints D (G ⧸ S)) :
    w (a⁻¹ * b) * w (b⁻¹ * c) = w (a⁻¹ * c) := by
  have h := hm (c⁻¹ ◃ D) (fixed_conj hc)
    (by rw [card_conj]; exact D.one_lt_card_iff_ne_bot.mpr hd) (b⁻¹ * c) (a⁻¹ * b)
  rw [← conj_mul, mul_inv_cancel_right, mul_assoc, mul_inv_cancel_left,
    ← conj_mul, mul_inv_cancel_right] at h
  exact (h (fixed_conj hb) (fixed_conj ha)).symm

/-- For a nontrivial subgroup `S` of a finite group, suppose unit weights in a
field are trivial on `S` and compose on transports with domain order greater
than one. Then there is an invariant kernel on left cosets with entries among
these weights. It composes on the fixed points of every nontrivial subgroup of
`S` and recovers the normalizer weights in the row indexed by the identity. -/
theorem coset_weights (hs : S ≠ ⊥) (hm : TransportLaw S 1 w) (ht : ∀ a ∈ S, w a = 1) :
    ∃ W : Matrix (G ⧸ S) (G ⧸ S) k, Invariant G W ∧ Composes S W ∧
      (∀ i j, ∃ a, W i j = ↑(w a)) ∧
      ∀ n : N S, W (↑(1 : G)) (↑(n : G)) = ↑(w n) := by
  classical
  let X := G ⧸ S
  let valid (i j : X) := ∃ D : Subgroup G, D ≠ ⊥ ∧
    i ∈ MulAction.fixedPoints D X ∧ j ∈ MulAction.fixedPoints D X
  let W : Matrix X X k := Matrix.of fun i j =>
    if valid i j then (w (i.out⁻¹ * j.out) : k) else 1
  have move (g : G) (i j : X) (h : valid i j) : valid (g • i) (g • j) := by
    obtain ⟨D, hd, fi, fj⟩ := h
    have fix (x : X) (fx : x ∈ MulAction.fixedPoints D X) :
        g • x ∈ MulAction.fixedPoints (g ◃ D) X := by
      rintro ⟨_, a, ha, rfl⟩
      change (g * a * g⁻¹) • g • x = _
      rw [← mul_smul, inv_mul_cancel_right, mul_smul, show a • x = x from fx ⟨a, ha⟩]
    exact ⟨g ◃ D, (g ◃ D).one_lt_card_iff_ne_bot.mp
      (by rw [card_conj]; exact D.one_lt_card_iff_ne_bot.mpr hd), fix i fi, fix j fj⟩
  have value (a b : G) (h : valid ↑a ↑b) : W ↑a ↑b = ↑(w (a⁻¹ * b)) := by
    simp only [W, Matrix.of_apply, ite_eq_left h]
    obtain ⟨D, hd, fa, fb⟩ := h
    have fa' := (QuotientGroup.out_eq' (a : X)).symm ▸ fa
    have fb' := (QuotientGroup.out_eq' (b : X)).symm ▸ fb
    have h₁ := coset_compose hm hd fa' fa fb'
    have h₂ := coset_compose hm hd fa fb fb'
    rw [ht _ (QuotientGroup.eq.mp (QuotientGroup.out_eq' (a : X))), one_mul] at h₁
    rw [ht _ (QuotientGroup.eq.mp (QuotientGroup.out_eq' (b : X)).symm), mul_one] at h₂
    rw [← h₁, ← h₂]
  have out (i j : X) (h : valid i j) : W i j = ↑(w (i.out⁻¹ * j.out)) := by
    simp [W, h]
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro g i j
    by_cases h : valid i j
    · have e (x : X) : (↑(g * x.out) : X) = g • x :=
        congrArg (g • ·) (QuotientGroup.out_eq' x)
      have v := value (g * i.out) (g * j.out) (by rw [e, e]; exact move g i j h)
      rw [e, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left] at v
      exact v.trans (out i j h).symm
    · have hn : ¬ valid (g • i) (g • j) := fun hh =>
        h (by simpa using move g⁻¹ _ _ hh)
      simp [W, h, hn]
  · intro D _ hd i l j fi fl fj
    rw [out i l ⟨D, hd, fi, fl⟩, out l j ⟨D, hd, fl, fj⟩, out i j ⟨D, hd, fi, fj⟩,
      ← Units.val_mul]
    congr 1
    exact coset_compose hm hd (by rwa [QuotientGroup.out_eq'])
      (by rwa [QuotientGroup.out_eq']) (by rwa [QuotientGroup.out_eq'])
  · intro i j
    by_cases h : valid i j
    · exact ⟨_, out i j h⟩
    · exact ⟨1, by simp [W, h, ht 1 (S.one_mem)]⟩
  · intro n
    rw [value 1 n ⟨S, hs, Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.mpr
      (N S).one_mem, Sylow.mem_fixedPoints_mul_left_cosets_iff_mem_normalizer.mpr n.2⟩,
      inv_one, one_mul]

end Endotrivial
