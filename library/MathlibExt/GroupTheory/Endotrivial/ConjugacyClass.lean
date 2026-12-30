/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.TransportDescent
public import MathlibExt.GroupTheory.SubgroupConjugates
import Mathlib.Tactic.Group
import Mathlib.Tactic.Choose

/-!
# Transports on a conjugacy class of p-subgroups

For prime p and weights in the units of a field of characteristic p, we extend a
partial weight on a Sylow subgroup of a finite group by one conjugacy class.
Choose P in this class so a Sylow subgroup R of its normalizer is a representative
where the old weight kills the filtration limit. For overlap with an older domain
L strictly containing D in the new class, apply the old law on the normalizer of D in L.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

local notation:73 g:74 " ◃ " D:73 => Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj g)) D
local notation:max "N " D:max => Subgroup.normalizer (SetLike.coe (D : Subgroup _))

variable {G k : Type} [Group G] [Field k] {p q : ℕ} {S P D R : Subgroup G}

/-- Conjugation leaves the set of conjugates unchanged. -/
theorem same_class (g : G) (D : Subgroup G) :
    (g ◃ D).conjugateSubgroups = D.conjugateSubgroups := by
  change Set.range (fun t : G => t ◃ g ◃ D) = Set.range fun t : G => t ◃ D
  ext E
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a * g, Endotrivial.conj_mul a g D⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a * g⁻¹, by dsimp only; rw [← Endotrivial.conj_mul, inv_mul_cancel_right]⟩

/-- For every finite subgroup `D ≤ S` of order greater than `q`, some conjugate
of `D` inside `S` has filtration limit on which the weight is identically one. -/
def HasRepresentatives (p q : ℕ) (S : Subgroup G) (w : G → kˣ) : Prop :=
  ∀ D ≤ S, q < Nat.card D →
    ∃ g : G, g ◃ D ≤ S ∧ ∀ a ∈ ⨆ i, rho p S i (g ◃ D), w a = 1

private theorem conjugate_sylow (hs : ∀ L ≤ N D, IsPGroup p L → ∃ t ∈ N D, t ◃ L ≤ R)
    (g : G) : ∀ L ≤ N (g ◃ D), IsPGroup p L → ∃ t ∈ N (g ◃ D), t ◃ L ≤ g ◃ R := by
  intro L hl hp
  have hback (A : Subgroup G) : g⁻¹ ◃ g ◃ A = A := by
    rw [← Endotrivial.conj_mul, inv_mul_cancel, Endotrivial.conj_one]
  have h : g⁻¹ ◃ L ≤ N D := by
    have e := (Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) hl).trans
      (Subgroup.le_normalizer_map _)
    rwa [hback] at e
  obtain ⟨t, ht, htL⟩ := hs _ h (hp.map _)
  refine ⟨g * t * g⁻¹, Subgroup.le_normalizer_map (MulAut.conj g).toMonoidHom
    (Subgroup.mem_map_of_mem _ ht), ?_⟩
  rw [Endotrivial.conj_mul, Endotrivial.conj_mul]
  exact Subgroup.map_mono htL

variable [Finite G] [Fact p.Prime] {w : G → kˣ}

-- Start with a Sylow subgroup of the normalizer containing N_S(D), then
-- move the whole flag so that its top has the required kernel property.
private theorem place (s : Sylow p G) (hD : D < (s : Subgroup G))
    (hrep : HasRepresentatives p (Nat.card D) s w) :
    ∃ g : G, ∃ R : Subgroup G, g ◃ D < R ∧ R ≤ s ∧ R ≤ N (g ◃ D) ∧ IsPGroup p R ∧
      (∀ L ≤ N (g ◃ D), IsPGroup p L → ∃ t ∈ N (g ◃ D), t ◃ L ≤ R) ∧
      ∀ a ∈ ⨆ i, rho p (s : Subgroup G) i R, w a = 1 := by
  have hA := Endotrivial.normalizer_growth s.isPGroup.isNilpotent hD
  obtain ⟨V, hav, hv, hV, hconj⟩ :=
    Endotrivial.sylow_over s.isPGroup.to_inf_left (inf_le_right (a := (s : Subgroup G))
      (b := N D))
  have hlt := hA.trans_le hav
  obtain ⟨t, ht⟩ := Endotrivial.into_sylow s hV
  obtain ⟨u, hu, hk⟩ := hrep _ ht (by rw [Endotrivial.card_conj]; exact Subgroup.card_lt_of_lt hlt)
  let g := u * t
  refine ⟨g, g ◃ V, ?_, (Endotrivial.conj_mul _ _ _).le.trans hu,
    (Subgroup.map_mono hv).trans (Subgroup.le_normalizer_map _), hV.map _,
    conjugate_sylow hconj g, ?_⟩
  · refine lt_of_le_not_ge (Subgroup.map_mono hlt.le) fun he => hlt.not_ge ?_
    exact (Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective).mp he
  · rw [show g ◃ V = u ◃ t ◃ V from Endotrivial.conj_mul _ _ _]
    exact hk

-- For each subgroup in the class, choose a transport carrying its relative
-- normalizer into R. At P itself use the identity.
omit [Fact p.Prime] in
private theorem transporter (hs : IsPGroup p S)
    (hr : R ≤ S) (hn : R ≤ N P)
    (hconj : ∀ L ≤ N P, IsPGroup p L → ∃ t ∈ N P, t ◃ L ≤ R)
    (hc : D ∈ P.conjugateSubgroups) :
    ∃ t : G, t ◃ D = P ∧ t ◃ (S ⊓ N D) ≤ R ∧ (D = P → t = 1) := by
  by_cases h : D = P
  · subst D
    obtain ⟨g, _, hg⟩ := hconj _ (inf_le_right (a := S)) hs.to_inf_left
    have e := Subgroup.card_le_of_le hg
    rw [Endotrivial.card_conj] at e
    have he := Subgroup.eq_of_le_of_card_ge (le_inf hr hn) e
    exact ⟨1, Endotrivial.conj_one P, (Endotrivial.conj_one _).le.trans he.ge, fun _ => rfl⟩
  change ∃ a : G, a ◃ P = D at hc
  obtain ⟨a, ha⟩ := hc
  have hback : a⁻¹ ◃ D = P := by
    rw [← ha, ← Endotrivial.conj_mul, inv_mul_cancel, Endotrivial.conj_one]
  have he : a⁻¹ ◃ (S ⊓ N D) ≤ N P := by
    have e := (Subgroup.map_mono (f := (MulAut.conj a⁻¹).toMonoidHom)
      (inf_le_right (a := S) (b := N D))).trans (Subgroup.le_normalizer_map _)
    rwa [hback] at e
  obtain ⟨v, hv, hv'⟩ := hconj _ he (hs.to_inf_left.map _)
  refine ⟨v * a⁻¹, ?_, (Endotrivial.conj_mul _ _ _).le.trans hv', fun e => (h e).elim⟩
  rw [Endotrivial.conj_mul, hback]
  exact Subgroup.conjAct_pointwise_smul_iff.mpr hv

private theorem overlap (hs : IsPGroup p S)
    (hm : Endotrivial.TransportLaw S (Nat.card P) w) (hr : R ≤ S)
    (f : G → kˣ) (hf : ∀ A ≤ R, P < A → ∀ x ∈ N P, x ◃ A ≤ R → f x = w x)
    {g t u : G} (ht : t ◃ D = P) (ht' : t ◃ (S ⊓ N D) ≤ R)
    (hu : u ◃ (g ◃ D) = P) (hu' : u ◃ (S ⊓ N (g ◃ D)) ≤ R)
    (hd : D < Endotrivial.domain S g) :
    (w u)⁻¹ * f (u * g * t⁻¹) * w t = w g := by
  obtain ⟨hl, hg⟩ := Endotrivial.le_domain.mp (le_refl (Endotrivial.domain S g))
  let A := Endotrivial.domain S g ⊓ N D
  have hA : D < A := Endotrivial.normalizer_growth (hs.to_le hl).isNilpotent hd
  have ha : A ≤ S := inf_le_left.trans hl
  have hga : g ◃ A ≤ S ⊓ N (g ◃ D) :=
    le_inf ((Subgroup.map_mono inf_le_left).trans hg)
      ((Subgroup.map_mono inf_le_right).trans (Subgroup.le_normalizer_map _))
  have hta : t ◃ A ≤ R := (Subgroup.map_mono (le_inf ha inf_le_right)).trans ht'
  have hlt : P < t ◃ A := by
    rw [← ht]
    exact lt_of_le_not_ge (Subgroup.map_mono hA.le) fun h =>
      hA.not_ge ((Subgroup.map_le_map_iff_of_injective (MulAut.conj t).injective).mp h)
  have huga : (u * g) ◃ A ≤ R :=
    (Endotrivial.conj_mul _ _ _).le.trans ((Subgroup.map_mono hga).trans hu')
  let x := u * g * t⁻¹
  have hxt : x * t = u * g := inv_mul_cancel_right _ _
  have hx : x ∈ N P := by
    have e : x ◃ P = P := by
      calc
        _ = x ◃ t ◃ D := by rw [ht]
        _ = P := by rw [← Endotrivial.conj_mul, hxt, Endotrivial.conj_mul, hu]
    exact Subgroup.conjAct_pointwise_smul_iff.mp e
  have hxa : x ◃ t ◃ A ≤ R := by rw [← Endotrivial.conj_mul, hxt]; exact huga
  have hc : Nat.card P < Nat.card A := by
    rw [← ht, Endotrivial.card_conj]
    exact Subgroup.card_lt_of_lt hA
  have hw := hm A ha hc t x (hta.trans hr)
    (by rw [hxt]; exact huga.trans hr)
  rw [hxt, hm A ha hc g u (hga.trans inf_le_left) (huga.trans hr)] at hw
  rw [hf _ hta hlt x hx hxa, mul_assoc, ← hw, inv_mul_cancel_left]

variable [CharP k p]

/-- In a finite group, fix a Sylow subgroup for a prime `p` and a field of
characteristic `p`. Suppose a weight with values in a subgroup `B` of the units
obeys the transport law and has representatives killing the filtration above
order `q`. For the conjugacy class of a nontrivial proper subgroup of order
`q` in the Sylow subgroup, there are weights in `B` indexed by the source
subgroup. They compose on transports within the Sylow subgroup on this class,
agree with the old weight when the domain strictly contains the source, and
kill the filtration at some representative in the Sylow subgroup. -/
theorem extend_class (s : Sylow p G) (B : Subgroup kˣ)
    (hb : ∀ g, w g ∈ B) (hm : Endotrivial.TransportLaw s q w)
    (hrep : HasRepresentatives p q s w) (C : Set (Subgroup G))
    (hc : ∃ D < (s : Subgroup G), D ≠ ⊥ ∧ Nat.card D = q ∧ C = D.conjugateSubgroups) :
    ∃ v : Subgroup G → G → kˣ, (∀ D g, v D g ∈ B) ∧
      (∀ D ∈ C, D ≤ s → ∀ g h : G, g ◃ D ≤ s → (h * g) ◃ D ≤ s →
        v D (h * g) = v (g ◃ D) h * v D g) ∧
      (∀ D ∈ C, ∀ g : G, D < Endotrivial.domain s g → v D g = w g) ∧
      ∃ P ∈ C, P ≤ s ∧ ∀ a ∈ ⨆ i, rho p (s : Subgroup G) i P, v P a = 1 := by
  obtain ⟨D, hd, hd', rfl, rfl⟩ := hc
  obtain ⟨a, R, hpr, hr, hn, hR, hconj, hk⟩ := place s hd hrep
  let P := a ◃ D
  have hpc : P.conjugateSubgroups = D.conjugateSubgroups := same_class a D
  have hcard : Nat.card P = Nat.card D := Endotrivial.card_conj a D
  have hp : P ≠ ⊥ := P.one_lt_card_iff_ne_bot.mp
    (hcard.symm ▸ D.one_lt_card_iff_ne_bot.mpr hd')
  rw [← hcard] at hm
  obtain ⟨f, hf, fm, fk, fe⟩ :=
    extend_normalizer hp hpr hr hn hR hconj w hm hk
  have choose_t (E : Subgroup G) (hE : E ∈ D.conjugateSubgroups) :
      ∃ t : G, t ◃ E = P ∧ t ◃ ((s : Subgroup G) ⊓ N E) ≤ R ∧ (E = P → t = 1) :=
    transporter s.isPGroup hr hn hconj (hpc.symm ▸ hE)
  choose! t ht using choose_t
  have mem (E : Subgroup G) (he : E ∈ D.conjugateSubgroups) (g : G) :
      g ◃ E ∈ D.conjugateSubgroups := by
    change ∃ b : G, b ◃ D = E at he
    obtain ⟨b, rfl⟩ := he
    exact ⟨g * b, Endotrivial.conj_mul _ _ _⟩
  let x (E : Subgroup G) (g : G) := t (g ◃ E) * g * (t E)⁻¹
  have hx (E : Subgroup G) (he : E ∈ D.conjugateSubgroups) (g : G) : x E g ∈ N P := by
    have e : x E g ◃ P = P := by
      calc
        _ = x E g ◃ t E ◃ E := by rw [(ht E he).1]
        _ = P := by
          rw [← Endotrivial.conj_mul, show x E g * t E = t (g ◃ E) * g from
            inv_mul_cancel_right _ _, Endotrivial.conj_mul, (ht _ (mem E he g)).1]
    exact Subgroup.conjAct_pointwise_smul_iff.mp e
  refine ⟨fun E g => (w (t (g ◃ E)))⁻¹ * f (x E g) * w (t E), ?_, ?_, ?_, ?_⟩
  · intro E g
    obtain ⟨b, e⟩ := hf (x E g)
    exact B.mul_mem (B.mul_mem (B.inv_mem (hb _)) (e.symm ▸ hb b)) (hb _)
  · intro E he _ g h _ _
    have e : x E (h * g) = x (g ◃ E) h * x E g := by
      dsimp only [x]
      rw [Endotrivial.conj_mul]
      group
    dsimp only
    rw [e, fm _ (hx _ (mem E he g) h) _ (hx E he g), Endotrivial.conj_mul]
    group
  · intro E he g hl
    exact overlap s.isPGroup hm hr f fe (ht E he).1 (ht E he).2.1
      (ht _ (mem E he g)).1 (ht _ (mem E he g)).2.1 hl
  · have hmem : P ∈ D.conjugateSubgroups := ⟨a, rfl⟩
    refine ⟨P, hmem, hpr.le.trans hr, ?_⟩
    intro g hg
    have he : g ◃ P = P := Subgroup.conjAct_pointwise_smul_iff.mpr
      ((rho_limit p (s : Subgroup G) P).1 hg)
    dsimp only [x]
    rw [he, (ht P hmem).2.2 rfl, one_mul, inv_one, mul_one, fk g hg, mul_one, inv_mul_cancel]

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
