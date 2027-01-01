/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Endotrivial.ResidualFlags
import Mathlib.Tactic.Group
import Mathlib.Tactic.Choose

/-!
# Extension at a subgroup normalizer

Let P < R ≤ S in a finite group for a nontrivial P and a Sylow p-subgroup
R of N_G(P). For prime p and weights in the units of a field of characteristic p,
extend the restriction to N_G(R) ∩ N_G(P) to a character on N_G(P).
This uses the filtration condition at R and multiplicativity above the order
of P. The character agrees with the old weight on transports in N_G(P)
strictly above P inside R.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted

local notation:73 g:74 " ◃ " D:73 => Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj g)) D
local notation:max "N " D:max => Subgroup.normalizer (SetLike.coe (D : Subgroup _))

variable {G k : Type} [Group G] [Field k] {p : ℕ} {S P R K H J : Subgroup G}

private theorem frattini [Finite G] [Fact p.Prime]
    (hr : R ≤ K) (hp : IsPGroup p R)
    (hs : ∀ L ≤ K, IsPGroup p L → ∃ t ∈ K, t ◃ L ≤ R)
    (hh : H ≤ K) (hall : ∀ L ≤ K, IsPGroup p L → L ≤ H) :
    ∀ g ∈ K, ∃ a ∈ K ⊓ N R, a * g⁻¹ ∈ H := by
  obtain ⟨V, hrv, hv, hV, hconj⟩ := Endotrivial.sylow_over hp (hall R hr hp)
  obtain ⟨t, _, ht⟩ := hs V (hv.trans hh) hV
  have hcard := Subgroup.card_le_of_le ht
  rw [Endotrivial.card_conj] at hcard
  have he := Subgroup.eq_of_le_of_card_ge hrv hcard
  intro g hg
  have hgr : g ◃ R ≤ K := Subgroup.conj_smul_le_of_le hr ⟨g, hg⟩
  obtain ⟨u, hu, hgu⟩ := hconj _ (hall _ hgr (hp.map _)) (hp.map _)
  refine ⟨u * g, ⟨K.mul_mem (hh hu) hg, Subgroup.conjAct_pointwise_smul_iff.mp ?_⟩, ?_⟩
  · apply Subgroup.eq_of_le_of_card_ge _ (Endotrivial.card_conj _ _).ge
    change (u * g) ◃ R ≤ R
    rw [Endotrivial.conj_mul]
    exact hgu.trans he.ge
  · simpa using hu

private theorem descend (w : G → kˣ) (hj : J ≤ K) (hh : H ≤ K) (hn : K ≤ N H)
    (hf : ∀ g ∈ K, ∃ a ∈ J, a * g⁻¹ ∈ H)
    (hm : ∀ a ∈ J, ∀ b ∈ J, w (a * b) = w a * w b)
    (hk : ∀ a ∈ J, a ∈ H → w a = 1) :
    ∃ f : G → kˣ, (∀ g, ∃ a, f g = w a) ∧
      (∀ a ∈ K, ∀ b ∈ K, f (a * b) = f a * f b) ∧
      (∀ g ∈ J, f g = w g) ∧ ∀ g ∈ H, f g = 1 := by
  choose! r hr hr' using hf
  have agree (g : G) (hg : g ∈ K) (x : G) (hx : x ∈ J) (hxg : x * g⁻¹ ∈ H) :
      w (r g) = w x := by
    have hhx : r g * x⁻¹ ∈ H := by
      simpa [mul_assoc] using H.mul_mem (hr' g hg) (H.inv_mem hxg)
    have hjx := J.mul_mem (hr g hg) (J.inv_mem hx)
    rw [← one_mul (w x), ← hk _ hjx hhx, ← hm _ hjx _ hx, inv_mul_cancel_right]
  refine ⟨fun g => w (r g), fun g => ⟨r g, rfl⟩, ?_, ?_, ?_⟩
  · intro a ha b hb
    refine (agree _ (K.mul_mem ha hb) _ (J.mul_mem (hr a ha) (hr b hb)) ?_).trans
      (hm _ (hr a ha) _ (hr b hb))
    have h := (Subgroup.mem_normalizer_iff.mp (hn ha) _).mp (hr' b hb)
    convert H.mul_mem (hr' a ha) h using 1
    group
  · exact fun g hg => agree g (hj hg) g hg (by simp)
  · intro g hg
    exact (agree _ (hh hg) 1 J.one_mem (by simpa using H.inv_mem hg)).trans
      (hk _ J.one_mem H.one_mem)

variable [Finite G] [Fact p.Prime] [CharP k p]

/-- Let `P < R ≤ S` in a finite group, with `P` nontrivial and `R` a Sylow
p-subgroup of the normalizer of `P`, as witnessed by conjugacy into `R`.
Suppose `p` is prime, `k` is a field of characteristic `p`, and a weight
`G → kˣ` is multiplicative on transports in `S` above the order of `P`
and kills the filtration limit at `R`.
Then a function taking values of the weight restricts to a character of
the normalizer of `P` killing the limit at `P`. Within this normalizer the
function agrees with the weight on transports between subgroups of `R`
strictly containing `P`. -/
theorem extend_normalizer (hp : P ≠ ⊥) (hpr : P < R) (hr : R ≤ S) (hrp : R ≤ N P)
    (hR : IsPGroup p R) (hs : ∀ L ≤ N P, IsPGroup p L → ∃ t ∈ N P, t ◃ L ≤ R)
    (w : G → kˣ) (hm : Endotrivial.TransportLaw S (Nat.card P) w)
    (hk : ∀ a ∈ ⨆ i, rho p S i R, w a = 1) :
    ∃ f : G → kˣ, (∀ g, ∃ a, f g = w a) ∧
      (∀ a ∈ N P, ∀ b ∈ N P, f (a * b) = f a * f b) ∧
      (∀ a ∈ ⨆ i, rho p S i P, f a = 1) ∧
      ∀ D ≤ R, P < D → ∀ g ∈ N P, g ◃ D ≤ R → f g = w g := by
  obtain ⟨hu, hn, hall⟩ := rho_limit p S P
  have hj : ∀ a ∈ N P ⊓ N R, ∀ b ∈ N P ⊓ N R, w (a * b) = w a * w b := by
    intro a ha b hb
    have hfix (x : G) (hx : x ∈ N R) : x ◃ R ≤ S :=
      (show x ◃ R = R from Subgroup.conjAct_pointwise_smul_iff.mpr hx).le.trans hr
    exact hm R hr (Subgroup.card_lt_of_lt hpr) b a (hfix b hb.2)
      (hfix _ ((N R).mul_mem ha.2 hb.2))
  obtain ⟨f, hf, fm, fj, fk⟩ := descend w inf_le_left hu hn (frattini hrp hR hs hu hall) hj
    (fun a ha h => hk a (rho_intersection p (hpr.le.trans hr) hp R ⟨ha.2, h⟩))
  refine ⟨f, hf, fm, fk, ?_⟩
  intro D hd hd' g hg hgd
  apply div_eq_one.mp
  apply Endotrivial.transport_vanishes hR hrp hs le_rfl (fun x => f x / w x)
    _ _ hd hd' hg hgd
  · exact fun a ha hb => div_eq_one.mpr (fj a ⟨ha, hb⟩)
  · intro E he he' a ha b hb hae hbae
    rw [fm b hb a ha, hm E (he.trans hr) (Subgroup.card_lt_of_lt he') a b
      (hae.trans hr) (hbae.trans hr), div_mul_div_comm]

end MathlibExt.GroupTheory.CarlsonThevenazConjectureOWR13681Problem015Wanted
