/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

public section

namespace WantedExt.Geometry.TwoGeneratorCyclicWreathProductWanted

universe u v

/-- **Two-generator subgroups of cyclic wreath products preserving property (T).**
Let $G$ be a discrete group whose finite generation is witnessed by a generating
$d$-tuple, with $d\ge 1$, and put $D=[G,G]$. For $n>2^{2^{2d}}$, let
$C_n=\langle z\rangle$ be cyclic of order $n$, acting on $G^{C_n}$ by
$(t\cdot f)(i)=f(t^{-1}i)$. There is an $a\in G^{C_n}$ such that
$H=\langle a,z\rangle$ in $G^{C_n}\rtimes C_n$ contains $D^{C_n}$.
If $G$ has Kazhdan's property $(T)$, then $D^{C_n}$ has finite index in $H$
and $H$ has property $(T)$. Here property $(T)$ means that every unitary
representation on a complex Hilbert space with almost invariant unit vectors
has a nonzero invariant vector: for each finite set and each $\varepsilon>0$,
one unit vector must have displacement less than $\varepsilon$ under every
element of that set.

Source: Mikhail Ershov, Gili Golan, and Mark Sapir, *The Tarski numbers of
groups*, arXiv:1401.2202v4, §4.2, Theorem 4.4(a,c). -/
theorem_wanted exists_commutatorPower_le_closure_pair
    (d : ℕ) (_hd : 1 ≤ d) (G : Type u) [_groupG : Group G] [_fg : Group.FG G]
    (s : Fin d → G) (_hs : Subgroup.closure (Set.range s) = ⊤)
    (n : ℕ) (_hn : (2 : ℕ) ^ ((2 : ℕ) ^ (2 * d)) < n) :
    let hasT (Γ : Type u) [_groupΓ : Group Γ] : Prop :=
      ∀ (E : Type v) [_norm : NormedAddCommGroup E] [_inner : InnerProductSpace ℂ E]
        [_complete : CompleteSpace E] (ρ : Representation ℂ Γ E),
        (∀ (g : Γ) (x : E), ‖ρ g x‖ = ‖x‖) →
        (∀ (F : Finset Γ) (ε : ℝ), 0 < ε →
          ∃ x : E, ‖x‖ = 1 ∧ ∀ g ∈ F, ‖ρ g x - x‖ < ε) →
        ∃ x : E, x ≠ 0 ∧ ∀ g : Γ, ρ g x = x
    let C := Multiplicative (ZMod n)
    let z : C := Multiplicative.ofAdd (1 : ZMod n)
    let D : Subgroup G := commutator G
    ∀ (σ : C →* MulAut (C → G))
      (_hshift : ∀ (t : C) (f : C → G) (i : C), σ t f i = f (t⁻¹ * i)),
      let W := SemidirectProduct (C → G) C σ
      let ι : (C → G) →* W := SemidirectProduct.inl (φ := σ)
      let K : Subgroup W := (Subgroup.pi (Set.univ : Set C) (fun _ : C => D)).map ι
      ∃ a : C → G,
        let H : Subgroup W := Subgroup.closure ({ι a, (⟨1, z⟩ : W)} : Set W)
        K ≤ H ∧ (hasT G → (K.subgroupOf H).FiniteIndex ∧ hasT H)

end WantedExt.Geometry.TwoGeneratorCyclicWreathProductWanted
