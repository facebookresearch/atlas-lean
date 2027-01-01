/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Pairing
public import Mathlib.GroupTheory.CoprodI

/-!
# A marked sphere from a free-product boundary

The reduced-word form gives a unit turn on every nonempty alternating boundary of
trivial product. On the full dart set, pair the sides before changing
distinguished letters. Assume that values are invariant under their factors and
both labelings transport the same colors. If the changes occupy one dart or two
darts of different values, their vertices become marked.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MulOpposite Monoid Monoid.CoprodI MetaMathlibExt

variable {D : Type} {C L : Type*} {K : Bool → Type*} [∀ i, Group (K i)]
  {s : Finset D} {F J : Perm D} {t : D → Bool} {p : D → C}

/-- The two factor subgroups of the indexed free product. -/
def factor (K : Bool → Type*) [∀ i, Group (K i)] (i : Bool) : Subgroup (CoprodI K) :=
  (of : K i →* CoprodI K).range

section NormalForm

variable [MulAction (CoprodI K)ᵐᵒᵖ C] {w : D → CoprodI K}

private theorem reduced (h : Boundary (factor K) s F t p w)
    (ne : ∀ d ∈ s, w d ≠ 1) {a b : D} {l : List D} (ha : a ∈ s) (e : Segment F a l b) :
    ∃ u : Word K, u.fstIdx = some (t a) ∧ u.prod = w a * (l.map w).prod := by
  induction l generalizing a with
  | nil =>
    obtain ⟨x, ex⟩ := h.typed a ha
    have nx : x ≠ 1 := fun eq => ne a ha (ex.symm.trans (by rw [eq, map_one]))
    exact ⟨Word.cons x Word.empty (by simp [Word.fstIdx]) nx, Word.fstIdx_cons _ _ _ _,
      by simp [ex]⟩
  | cons d l ih =>
    obtain ⟨ad, e⟩ := e
    subst d
    obtain ⟨u, hu, prod⟩ := ih ((h.closed _).mpr ha) e
    obtain ⟨x, ex⟩ := h.typed a ha
    have nx : x ≠ 1 := fun eq => ne a ha (ex.symm.trans (by rw [eq, map_one]))
    exact ⟨Word.cons x u (by simpa [hu] using h.flip a ha) nx, Word.fstIdx_cons _ _ _ _,
      by simp [prod, ex]⟩

variable [Finite D]

/-- On a finite dart type, a nonempty alternating face of trivial product over the
two factors has an identity turn, by `Monoid.CoprodI.Word.equiv`. -/
theorem Boundary.unit (h : Boundary (factor K) s F t p w) : ∃ d ∈ s, w d = 1 := by
  classical
  by_contra! ne
  obtain ⟨a, ha⟩ := h.nonempty
  obtain ⟨xs, c⟩ := circuit_exists F a
  obtain ⟨u, hd, prod⟩ := reduced h ne ha c.route
  rw [c.product (h.balanced a ha)] at prod
  have eq : u = Word.empty := Word.equiv.symm.injective prod
  simp [eq, Word.fstIdx] at hd

/-- On a finite dart type, a free-product boundary has a pairing with trivial
vertex products and equal colors on partner darts. -/
theorem Boundary.pair_factor (h : Boundary (factor K) s F t p w) : ∃ J, Pairing s F J t p w :=
  h.pair (fun _ _ _ b => b.unit)

end NormalForm

variable {G : Type*} [Group G] [MulAction Gᵐᵒᵖ C] {w u : D → G}
  {v : Bool → C → L} {U : Bool → Subgroup G}

/-- Elements of either factor preserve the value of their own type. -/
def Invariant (U : Bool → Subgroup G) (v : Bool → C → L) : Prop :=
  ∀ i (x : G), x ∈ U i → ∀ q, v i (op x • q) = v i q

variable [Fintype D]

/-- In a pairing of a full boundary, change just one label or two at
different values. If the old and new labels transport the same colors
and the old factors preserve their values, the new diagram is offending. -/
theorem Boundary.mark (h : Boundary U Finset.univ F t p w)
    (k : Pairing Finset.univ F J t p w) (inv : Invariant U v)
    (chg : Offending Finset.univ ⊥ (fun d => w d ≠ u d) (values v t p))
    (step : ∀ d, op (u (F d)) • p d = p (F d)) :
    Diagram Finset.univ F J t p (values v t p) u := by
  let V := F * J
  let m := marked V u
  let l := values v t p
  have value (x) : l (F (J x)) = l x := by
    have hx := Finset.mem_univ x
    have hj := Finset.mem_univ (J x)
    have eq : t (F (J x)) = t x := by
      rw [Bool.eq_not_of_ne (h.flip _ hj), Bool.eq_not_of_ne (k.partnerType x hx), Bool.not_not]
    unfold l values
    rw [← h.step _ hj, inv _ _ (h.typed _ (Finset.mem_univ _)), k.color _ hx, eq]
  have le : SameCycle.setoid V ≤ Setoid.ker l := sameCycle_setoid_le_iff.mpr fun x => (value x).symm
  have hit (x) (e : w x ≠ u x) : m x := by
    apply (k.balance _ (Finset.mem_univ x)).change e
    intro d hd nd
    by_contra ne
    exact nd (chg.apart _ (Finset.mem_univ _) ne _ (Finset.mem_univ _) e (le hd.symm))
  have near (x) (e : m x) : ∃ a, V.SameCycle x a ∧ w a ≠ u a := by
    by_contra! eq
    obtain ⟨z, hz⟩ := k.balance _ (Finset.mem_univ x)
    exact e ⟨z, fun d hd => by rw [← eq d hd]; exact hz d hd⟩
  refine ⟨k.toBipartiteSphere, k.color, fun d _ => step d, value, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := chg.present
    exact ⟨x, hx, hit x e⟩
  · intro x _ mx y _ my eq
    obtain ⟨a, ha, ea⟩ := near x mx
    obtain ⟨b, hb, eb⟩ := near y my
    have h₁ : l a = l x := le ha.symm
    have h₂ : l y = l b := le hb
    have ab : a = b := chg.apart _ (Finset.mem_univ _) ea _ (Finset.mem_univ _) eb
      (h₁.trans (eq.trans h₂))
    exact ha.trans (ab.symm ▸ hb.symm)
  intro x _ mx y _ my z _ mz
  obtain ⟨a, ha, ea⟩ := near x mx
  obtain ⟨b, hb, eb⟩ := near y my
  obtain ⟨c, hc, ec⟩ := near z mz
  have e : a = b ∨ a = c ∨ b = c :=
    chg.few _ (Finset.mem_univ _) ea _ (Finset.mem_univ _) eb _ (Finset.mem_univ _) ec
  rcases e with rfl | rfl | rfl
  · exact .inl (ha.trans hb.symm)
  · exact .inr (.inl (ha.trans hc.symm))
  exact .inr (.inr (hb.trans hc.symm))

end MathlibExt.GroupTheory.PeriodicStabilizer
