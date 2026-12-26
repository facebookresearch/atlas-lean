/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.ConjugacyClass
import Mathlib.Tactic.Choose

/-!
# From the filtration criterion to a transport weight

At each order the classes give compatible values. If a transporter admits
two distinct domains of the current order, its largest domain is larger
and both values are the old value. Descending from the Sylow subgroup thus
keeps a single weight per group element.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

local notation:73 g:74 " ◃ " D:73 => Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj g)) D
local notation:max "N " D:max => Subgroup.normalizer (SetLike.coe (D : Subgroup _))
local notation "dom" => Endotrivial.domain

variable {G k : Type} [Group G] [Finite G] [Field k] {p q : ℕ}
  [Fact p.Prime] [CharP k p] {w : G → kˣ}

private theorem lower_cutoff (s : Sylow p G) (hq : 1 < q) (hs : q < Nat.card s)
    (B : Subgroup kˣ) (hb : ∀ g, w g ∈ B)
    (hm : Endotrivial.TransportLaw s q w) (hrep : HasRepresentatives p q s w) :
    ∃ u : G → kˣ, (∀ g, u g ∈ B) ∧ Endotrivial.TransportLaw s (q - 1) u ∧
      HasRepresentatives p (q - 1) s u ∧ ∀ g ∈ N (s : Subgroup G), u g = w g := by
  classical
  let S := (s : Subgroup G)
  change q < Nat.card S at hs
  let valid (C : Set (Subgroup G)) :=
    ∃ D < S, D ≠ ⊥ ∧ Nat.card D = q ∧ C = D.conjugateSubgroups
  have hv (D : Subgroup G) (hd : D ≤ S) (hc : Nat.card D = q) :
      valid D.conjugateSubgroups :=
    ⟨D, lt_of_le_not_ge hd fun h => hs.not_ge (hc ▸ Subgroup.card_le_of_le h),
      D.one_lt_card_iff_ne_bot.mp (hc.symm ▸ hq), hc, rfl⟩
  have pick (C : Set (Subgroup G)) (h : valid C) := extend_class s B hb hm hrep C h
  choose! v hv' using pick
  let u (g : G) :=
    if Nat.card (dom S g) = q then v (dom S g).conjugateSubgroups (dom S g) g else w g
  have old (D : Subgroup G) (hd : D ≤ S) (hc : q < Nat.card D) (g : G)
      (hg : g ◃ D ≤ S) : u g = w g := by
    have h := hc.trans_le (Subgroup.card_le_of_le (Endotrivial.le_domain.mpr ⟨hd, hg⟩))
    exact ite_eq_right h.ne'
  have new (D : Subgroup G) (hd : D ≤ S) (hc : Nat.card D = q) (g : G)
      (hg : g ◃ D ≤ S) : u g = v D.conjugateSubgroups D g := by
    have h := Endotrivial.le_domain.mpr ⟨hd, hg⟩
    rcases h.eq_or_lt with e | e
    · unfold u
      rw [← e, ite_eq_left hc]
    · have hlt := Subgroup.card_lt_of_lt e
      rw [hc] at hlt
      exact (ite_eq_right hlt.ne').trans (((hv' _ (hv D hd hc)).2.2.1 D
        ⟨1, Endotrivial.conj_one _⟩ g e).symm)
  have hfix (D : Subgroup G) (hd : D ≤ S) (a : G) (ha : a ∈ N D) : a ◃ D ≤ S :=
    (show a ◃ D = D from Subgroup.conjAct_pointwise_smul_iff.mpr ha).le.trans hd
  refine ⟨u, ?_, ?_, ?_, fun g hg => old S le_rfl hs g (hfix _ le_rfl g hg)⟩
  · intro g
    dsimp only [u]
    split
    · next h => exact (hv' _ (hv _ inf_le_left h)).1 _ _
    · exact hb g
  · intro D hd hc g h hg hh
    have hmid : h ◃ g ◃ D ≤ S := (Endotrivial.conj_mul h g D).ge.trans hh
    by_cases e : Nat.card D = q
    · rw [new D hd e _ hh, new D hd e _ hg, new _ hg ((Endotrivial.card_conj g D).trans e) h hmid,
        same_class]
      exact (hv' _ (hv D hd e)).2.1 D ⟨1, Endotrivial.conj_one _⟩ hd g h hg hh
    · have lt : q < Nat.card D := by omega
      rw [old D hd lt _ hh, old D hd lt _ hg,
        old _ hg (by rw [Endotrivial.card_conj]; exact lt) h hmid, hm D hd lt g h hg hh]
  · intro D hd hc
    by_cases e : Nat.card D = q
    · obtain ⟨P, hp, hp', hker⟩ := (hv' _ (hv D hd e)).2.2.2
      change ∃ g : G, g ◃ D = P at hp
      obtain ⟨g, rfl⟩ := hp
      refine ⟨g, hp', ?_⟩
      intro a ha
      have hn := (rho_limit p S (g ◃ D)).1 ha
      rw [new _ hp' ((Endotrivial.card_conj g D).trans e) a (hfix _ hp' a hn), same_class]
      exact hker a ha
    · have lt : q < Nat.card D := by omega
      obtain ⟨g, hg, hk⟩ := hrep D hd lt
      refine ⟨g, hg, ?_⟩
      intro a ha
      have hn := (rho_limit p S (g ◃ D)).1 ha
      exact (old _ hg (by rw [Endotrivial.card_conj]; exact lt) a (hfix _ hg a hn)).trans (hk a ha)

/-- For a nontrivial Sylow subgroup `s` of a finite group, a prime `p` and a
field of characteristic `p`, any character of its normalizer killing
`rhoInfty p s` extends to a weight multiplicative on transports between
nontrivial subgroups of `s`, taking values in the character's image. -/
theorem exists_transport (s : Sylow p G) (hs : (s : Subgroup G) ≠ ⊥)
    (χ : N (s : Subgroup G) →* kˣ)
    (hk : rhoInfty p (s : Subgroup G) ≤ χ.ker.map (N (s : Subgroup G)).subtype) :
    ∃ w : G → kˣ, (∀ g, w g ∈ χ.range) ∧ Endotrivial.TransportLaw s 1 w ∧
      ∀ n : N (s : Subgroup G), w n = χ n := by
  classical
  let S := (s : Subgroup G)
  let ok (m : ℕ) := ∃ w : G → kˣ, (∀ g, w g ∈ χ.range) ∧
    Endotrivial.TransportLaw S m w ∧ HasRepresentatives p m S w ∧
    ∀ n : N S, w n = χ n
  have hS : 1 < Nat.card S := S.one_lt_card_iff_ne_bot.mpr hs
  have initial : ok (Nat.card S - 1) := by
    let w : G → kˣ := fun g => if h : g ∈ N S then χ ⟨g, h⟩ else 1
    have hw (n : N S) : w n = χ n := by simp [w, n.2]
    have whole (D : Subgroup G) (hd : D ≤ S) (hc : Nat.card S - 1 < Nat.card D) : D = S :=
      Subgroup.eq_of_le_of_card_ge hd (by omega)
    refine ⟨w, ?_, ?_, ?_, hw⟩
    · intro g
      dsimp only [w]
      split
      · exact ⟨_, rfl⟩
      · exact χ.range.one_mem
    · intro D hd hc g h hg hh
      obtain rfl := whole D hd hc
      have norm (a : G) (ha : a ◃ S ≤ S) : a ∈ N S :=
        Subgroup.conjAct_pointwise_smul_iff.mp
          (Subgroup.eq_of_le_of_card_ge ha (Endotrivial.card_conj a S).ge)
      have h₁ := norm g hg
      have h₂ := (N S).mul_mem (norm _ hh) ((N S).inv_mem h₁)
      rw [mul_inv_cancel_right] at h₂
      let a : N S := ⟨h, h₂⟩
      let b : N S := ⟨g, h₁⟩
      exact (hw (a * b)).trans ((map_mul χ a b).trans (congrArg₂ (· * ·) (hw a).symm (hw b).symm))
    · intro D hd hc
      refine ⟨1, (Endotrivial.conj_one _).le.trans hd, ?_⟩
      rw [Endotrivial.conj_one, whole D hd hc]
      intro g hg
      obtain ⟨n, hn, rfl⟩ := hk hg
      exact (hw n).trans (MonoidHom.mem_ker.mp hn)
  have descent (m : ℕ) (h : m ≤ Nat.card S - 1) : 1 ≤ m → ok m := by
    induction h using Nat.decreasingInduction with
    | self => exact fun _ => initial
    | of_succ m hm ih =>
      intro h
      obtain ⟨w, hb, hw, hre, he⟩ := ih (by omega)
      obtain ⟨u, hu, hum, hur, hue⟩ :=
        lower_cutoff (q := m + 1) s (by omega) (show _ < Nat.card S by omega) χ.range hb hw hre
      exact ⟨u, hu, hum, hur, fun n => (hue n n.2).trans (he n)⟩
  obtain ⟨w, hb, hw, _, he⟩ := descent 1 (by omega) le_rfl
  exact ⟨w, hb, hw, he⟩

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
