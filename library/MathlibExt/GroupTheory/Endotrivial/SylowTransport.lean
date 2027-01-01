/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.GroupTheory.Nilpotent

/-!
# Transport between subgroups of a Sylow subgroup

Write `g ◃ D` for the image of `D` by conjugation by `g`. A weight assigns a single
value to `g` for all the domains `D` that it transports into the Sylow subgroup.
For a prime p, a finite group and weights in the units of a field of characteristic p,
above a fixed normal p-subgroup, multiplicativity and triviality on the Sylow
normalizer force all these values to be one. The induction enlarges both ends
of an arrow by conjugating in the kernel of the weight on the target normalizer.
-/

@[expose] public section

namespace Endotrivial

local notation:73 g:74 " ◃ " D:73 => Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj g)) D
local notation "N" => Subgroup.normalizer

variable {G : Type*} [Group G] {p : ℕ} {K R D E P : Subgroup G}

/-- Conjugating a subgroup by a product acts by the right factor first,
by `Subgroup.map_map`. -/
theorem conj_mul (h g : G) (D : Subgroup G) : (h * g) ◃ D = h ◃ g ◃ D := by
  rw [map_mul, Subgroup.map_map]
  rfl

/-- Transport by the identity fixes every subgroup, by `Subgroup.map_id`. -/
theorem conj_one (D : Subgroup G) : (1 : G) ◃ D = D := by
  rw [map_one]
  exact D.map_id

/-- Conjugation preserves subgroup order, by `Subgroup.card_map_of_injective`. -/
theorem card_conj (g : G) (D : Subgroup G) : Nat.card ↥(g ◃ D) = Nat.card D :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

/-- The largest subgroup of `R` carried into `R` by conjugation by `g`. -/
def domain (R : Subgroup G) (g : G) : Subgroup G :=
  R ⊓ R.comap (MulAut.conj g).toMonoidHom

/-- By `Subgroup.map_le_iff_le_comap`, a subgroup lies in the domain exactly
when it and its conjugate both lie in `R`. -/
theorem le_domain {g : G} : D ≤ domain R g ↔ D ≤ R ∧ g ◃ D ≤ R := by
  rw [domain, le_inf_iff, Subgroup.map_le_iff_le_comap]

/-- A weight on transports in `R` composes on every finite subgroup `D ≤ R` of
order greater than `m` when the intermediate and final subgroups also lie in `R`.
Infinite subgroups have `Nat.card D = 0` and impose no condition. -/
def TransportLaw {A : Type*} [Mul A] (R : Subgroup G) (m : ℕ) (w : G → A) : Prop :=
  ∀ D ≤ R, m < Nat.card D → ∀ g h : G, g ◃ D ≤ R → (h * g) ◃ D ≤ R →
    w (h * g) = w h * w g

variable [Fact p.Prime]

/-- A unit of a field of characteristic `p` whose order divides a power of the prime
`p` is one, by `iterateFrobenius_inj`. -/
theorem unit_eq_one {k : Type*} [Field k] [CharP k p] {a : kˣ} {i : ℕ}
    (h : a ^ p ^ i = 1) : a = 1 := by
  apply Units.ext
  apply iterateFrobenius_inj k p i
  change (a : k) ^ p ^ i = (1 : k) ^ p ^ i
  rw [one_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one]

/-- A proper subgroup of a nilpotent subgroup `R` is strictly smaller than its
normalizer in `R`. This is `Group.normalizerCondition_of_isNilpotent` with
both subgroups viewed in the ambient group. -/
theorem normalizer_growth (hR : Group.IsNilpotent R) (h : D < R) : D < R ⊓ N D := by
  have hn := Group.normalizerCondition_of_isNilpotent (D.subgroupOf R)
    (lt_top_iff_ne_top.mpr (fun he => h.not_ge (Subgroup.subgroupOf_eq_top.mp he)))
  rw [← Subgroup.subgroupOf_normalizer_eq h.le] at hn
  exact ⟨le_inf h.le Subgroup.le_normalizer, fun he => hn.not_ge fun x hx => he ⟨x.2, hx⟩⟩

variable [Finite G]

/-- In a finite group, any p-subgroup can be conjugated into a given Sylow
p-subgroup for prime `p`, by `IsPGroup.exists_le_sylow` and Sylow conjugacy. -/
theorem into_sylow (S : Sylow p G) (hD : IsPGroup p D) : ∃ g : G, g ◃ D ≤ S := by
  obtain ⟨T, hT⟩ := hD.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G T S
  exact ⟨g, Subgroup.map_mono hT⟩

/-- For a prime `p`, a p-subgroup `D` of a subgroup `K` of a finite group lies in
a p-subgroup `R` of `K` into which every p-subgroup of `K` can be conjugated in `K`.
This is `IsPGroup.exists_le_sylow` with all subgroups viewed in the ambient group. -/
theorem sylow_over (hD : IsPGroup p D) (hd : D ≤ K) :
    ∃ R : Subgroup G, D ≤ R ∧ R ≤ K ∧ IsPGroup p R ∧
      ∀ E ≤ K, IsPGroup p E → ∃ g ∈ K, g ◃ E ≤ R := by
  obtain ⟨S, hS⟩ := (hD.comap_subtype (K := K)).exists_le_sylow
  refine ⟨S.map K.subtype, ?_, Subgroup.map_subtype_le _, S.isPGroup.map _, ?_⟩
  · exact fun x hx => ⟨⟨x, hd hx⟩, hS hx, rfl⟩
  · intro E he hE
    obtain ⟨g, hg⟩ := into_sylow S hE.comap_subtype
    refine ⟨g, g.2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨MulAut.conj g ⟨x, he hx⟩, hg ⟨⟨x, he hx⟩, hx, rfl⟩, rfl⟩

variable {k : Type*} [Field k] [CharP k p]

-- Loops at E form a group. Their kernel contains all the p-subgroups we
-- need to compare, so conjugacy inside the kernel preserves the weight.
omit [Finite G] in
private theorem loop_kernel (E K : Subgroup G) (w : G → kˣ)
    (hm : ∀ a ∈ K ⊓ N E, ∀ b ∈ K ⊓ N E, w (a * b) = w a * w b) :
    ∃ H : Subgroup G, H ≤ K ⊓ N E ∧ (∀ a ∈ H, w a = 1) ∧
      ∀ L ≤ K ⊓ N E, IsPGroup p L → L ≤ H := by
  let J := K ⊓ N E
  let f : J →* kˣ := MonoidHom.mk' (fun x => w x) fun a b => hm a a.2 b b.2
  refine ⟨f.ker.map J.subtype, Subgroup.map_subtype_le _, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact MonoidHom.mem_ker.mp ha
  · intro L hL hp a ha
    let x : J := ⟨a, hL ha⟩
    refine ⟨x, MonoidHom.mem_ker.mpr ?_, rfl⟩
    obtain ⟨i, hi⟩ := hp ⟨a, ha⟩
    have hx : x ^ p ^ i = 1 := Subtype.ext (congrArg L.subtype hi)
    exact unit_eq_one (p := p) (i := i) (by rw [← map_pow, hx, map_one])

/-- Let `R` be a Sylow p-subgroup of `K` in a finite group, expressed by the
property that every p-subgroup of `K` can be conjugated into `R` in `K`.
Suppose `p` is prime, `k` is a field of characteristic `p` and `K` normalizes `P`.
A weight in `kˣ` multiplicative on composable transports in `K` between
subgroups of `R` strictly containing `P` and trivial on the normalizer of `R`
in `K` is trivial on every such transport. -/
theorem transport_vanishes (hR : IsPGroup p R) (hr : R ≤ K)
    (hs : ∀ L ≤ K, IsPGroup p L → ∃ t ∈ K, t ◃ L ≤ R) (hn : K ≤ N P)
    (w : G → kˣ) (hw : ∀ g ∈ K, g ∈ N R → w g = 1)
    (hm : ∀ D ≤ R, P < D → ∀ g ∈ K, ∀ h ∈ K, g ◃ D ≤ R → (h * g) ◃ D ≤ R →
      w (h * g) = w h * w g)
    (hd : D ≤ R) (hp : P < D) {g : G} (hg : g ∈ K) (he : g ◃ D ≤ R) : w g = 1 := by
  induction hsize : Nat.card R - Nat.card D using Nat.strongRecOn generalizing D g with
  | ind n ih =>
    let E := g ◃ D
    have hcard : Nat.card E = Nat.card D := card_conj g D
    rcases hd.eq_or_lt with rfl | hd'
    · exact hw g hg (Subgroup.conjAct_pointwise_smul_iff.mp
        (Subgroup.eq_of_le_of_card_ge he hcard.ge))
    have he' : E < R := lt_of_le_of_ne he fun e =>
      (Subgroup.card_lt_of_lt hd').ne (hcard.symm.trans (congrArg (fun A : Subgroup G =>
        Nat.card A) e))
    have hpe : P < E := by
      have heq : g ◃ P = P := Subgroup.conjAct_pointwise_smul_iff.mpr (hn hg)
      have hle : P ≤ E := heq.ge.trans (Subgroup.map_mono hp.le)
      exact lt_of_le_of_ne hle fun h =>
        (Subgroup.card_lt_of_lt hp).ne ((congrArg (fun A : Subgroup G => Nat.card A) h).trans hcard)
    have larger (L : Subgroup G) (hl : L ≤ R) (hpl : P < L) (hc : Nat.card D < Nat.card L)
        (t : G) (ht : t ∈ K) (htl : t ◃ L ≤ R) : w t = 1 := by
      have := Subgroup.card_le_of_le hl
      exact ih _ (show Nat.card R - Nat.card L < n by omega) hl hpl ht htl rfl
    have loop (a : G) (ha : a ∈ K ⊓ N E) : a ◃ E = E :=
      Subgroup.conjAct_pointwise_smul_iff.mpr ha.2
    obtain ⟨H, hH, hker, hsub⟩ := loop_kernel (p := p) E K w fun a ha b hb =>
      hm E he hpe b hb.1 a ha.1 (by rw [loop b hb]; exact he)
        (by rw [conj_mul, loop b hb, loop a ha]; exact he)
    have hB := normalizer_growth hR.isNilpotent he'
    have hA := normalizer_growth hR.isNilpotent hd'
    have hb := hsub (R ⊓ N E) (inf_le_inf_right _ hr) hR.to_inf_left
    obtain ⟨V, hbv, hv, hV, hconj⟩ := sylow_over hR.to_inf_left hb
    have ha : g ◃ (R ⊓ N D) ≤ H := by
      apply hsub _ _ (hR.to_inf_left.map _)
      exact le_inf (Subgroup.conj_smul_le_of_le (inf_le_left.trans hr) ⟨g, hg⟩)
        ((Subgroup.map_mono inf_le_right).trans (Subgroup.le_normalizer_map _))
    obtain ⟨u, hu, huV⟩ := hconj _ ha (hR.to_inf_left.map _)
    obtain ⟨t, ht, htV⟩ := hs V (hv.trans (hH.trans inf_le_left)) hV
    have htB := (Subgroup.map_mono hbv).trans htV
    have wt := larger _ inf_le_left (hpe.trans hB)
      (hcard ▸ Subgroup.card_lt_of_lt hB) t ht htB
    have htu : (t * (u * g)) ◃ (R ⊓ N D) ≤ R := by
      rw [conj_mul, conj_mul]
      exact (Subgroup.map_mono huV).trans htV
    have wtu := larger _ inf_le_left (hp.trans hA)
      (Subgroup.card_lt_of_lt hA) _ (K.mul_mem ht (K.mul_mem (hH hu).1 hg)) htu
    have hue : (u * g) ◃ D = E := (conj_mul _ _ _).trans (loop u (hH hu))
    rw [hm D hd hp _ (K.mul_mem (hH hu).1 hg) t ht (hue.le.trans he)
        ((Subgroup.map_mono hA.le).trans htu),
      hm D hd hp g hg u (hH hu).1 he (hue.le.trans he), wt, hker u hu, one_mul, one_mul] at wtu
    exact wtu

end Endotrivial
