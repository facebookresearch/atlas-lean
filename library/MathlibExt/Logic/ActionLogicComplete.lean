/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.ActionLogic
import Mathlib.Order.Antisymmetrization
import MathlibExt.Logic.ActionLogicOmegaCut

/-!
# Completeness of action logic

## Main results

* `MathlibExt.ActionLogic.complete`: semantic validity implies derivability.
* `MathlibExt.ActionLogic.act_subset_omega`: every sequent derivable in ACT is derivable in ACTω.

Source: S. Kuznetsov, “Action Logic is Undecidable” (doi:10.1145/3445810). Page references are to
the [author's version](https://arxiv.org/abs/1912.11273v1).
-/

@[expose] public section

namespace MathlibExt.ActionLogic

universe u

private def erase {V : Type u} : {i : Bool} → Formula V i → Formula V false
  | _, .var x => .var x
  | _, .zero => .zero
  | _, .one => .one
  | _, .mul a b => .mul (erase a) (erase b)
  | _, .under a b => .under (erase a) (erase b)
  | _, .over b a => .over (erase b) (erase a)
  | _, .meet a b => .meet (erase a) (erase b)
  | _, .join a b => .join (erase a) (erase b)
  | _, .star _ => .one

private def starFree {V : Type u} : {i : Bool} → Formula V i → Prop
  | _, .var _ | _, .zero | _, .one => True
  | _, .mul a b | _, .under a b | _, .over a b | _, .meet a b | _, .join a b =>
      starFree a ∧ starFree b
  | _, .star _ => False

private def embed {V : Type u} : {i : Bool} → Formula V i → Formula V true
  | _, .var x => .var x
  | _, .zero => .zero
  | _, .one => .one
  | _, .mul a b => .mul (embed a) (embed b)
  | _, .under a b => .under (embed a) (embed b)
  | _, .over b a => .over (embed b) (embed a)
  | _, .meet a b => .meet (embed a) (embed b)
  | _, .join a b => .join (embed a) (embed b)
  | _, .star a => .star (embed a)

private theorem erase_embed_general {V : Type u} {i : Bool} (a : Formula V i) :
    erase (embed a) = erase a := by
  induction a <;> simp_all [embed, erase]

private theorem erase_false {V : Type u} : (a : Formula V false) → erase a = a
  | .var _ | .zero | .one => rfl
  | .mul a b => congrArg₂ Formula.mul (erase_false a) (erase_false b)
  | .under a b => congrArg₂ Formula.under (erase_false a) (erase_false b)
  | .over a b => congrArg₂ Formula.over (erase_false a) (erase_false b)
  | .meet a b => congrArg₂ Formula.meet (erase_false a) (erase_false b)
  | .join a b => congrArg₂ Formula.join (erase_false a) (erase_false b)

private theorem erase_embed {V : Type u} (a : Formula V false) : erase (embed a) = a := by
  rw [erase_embed_general, erase_false]

private theorem starFree_embed {V : Type u} (a : Formula V false) : starFree (embed a) := by
  generalize hi : false = i at a
  induction a <;> cases hi <;> simp_all [embed, starFree]

private theorem malc_embed {V : Type u} {Γ : List (Formula V false)} {a : Formula V false}
    (h : Derives .malc Γ a) : Derives .omega (Γ.map embed) (embed a) := by
  have general {s : System} {Γ : List (Formula V s.hasStar)} {a}
      (h : Derives s Γ a) :
      (match s with | .malc => Derives .omega (Γ.map embed) (embed a) | _ => True) := by
    induction h with
    | @ax s a =>
      cases s with
      | malc => simpa [embed] using (.ax _)
      | act | omega => trivial
    | @zeroL s Γ Δ c =>
      cases s with
      | malc =>
        simpa [embed] using
          (Derives.zeroL (s := .omega) (Γ := Γ.map embed) (Δ := Δ.map embed))
      | act | omega => trivial
    | @oneR s =>
      cases s with
      | malc => simpa [embed] using (Derives.oneR (s := .omega))
      | act | omega => trivial
    | @oneL s Γ Δ c d ih =>
      cases s with
      | malc =>
        simpa [embed] using
          (Derives.oneL (s := .omega) (Γ := Γ.map embed) (Δ := Δ.map embed) (by simpa using ih))
      | act | omega => trivial
    | @mulL s Γ Δ a b c d ih =>
      cases s with
      | malc =>
        simpa [embed] using
          (Derives.mulL (s := .omega) (Γ := Γ.map embed) (Δ := Δ.map embed) (by simpa using ih))
      | act | omega => trivial
    | @mulR s Γ Δ a b d e ih ij =>
      cases s with
      | malc => simpa [embed] using (Derives.mulR ih ij)
      | act | omega => trivial
    | @underL s Γ Δ P a b c d e ih ij =>
      cases s with
      | malc =>
        simpa [embed] using
          (Derives.underL (Γ := Γ.map embed) (Δ := Δ.map embed) ih (by simpa using ij))
      | act | omega => trivial
    | @underR s P a b d ih =>
      cases s with
      | malc => simpa [embed] using (Derives.underR (by simpa using ih))
      | act | omega => trivial
    | @overL s Γ Δ P a b c d e ih ij =>
      cases s with
      | malc =>
        simpa [embed] using
          (Derives.overL (Γ := Γ.map embed) (Δ := Δ.map embed) ih (by simpa using ij))
      | act | omega => trivial
    | @overR s P a b d ih =>
      cases s with
      | malc => simpa [embed] using (Derives.overR (by simpa using ih))
      | act | omega => trivial
    | @meetL₁ s Γ Δ a b c d ih =>
      cases s with
      | malc =>
        simpa [embed] using
          (Derives.meetL₁ (s := .omega) (Γ := Γ.map embed) (Δ := Δ.map embed) (b := embed b)
            (by simpa using ih))
      | act | omega => trivial
    | @meetL₂ s Γ Δ a b c d ih =>
      cases s with
      | malc =>
        simpa [embed] using
          (Derives.meetL₂ (s := .omega) (Γ := Γ.map embed) (Δ := Δ.map embed) (a := embed a)
            (by simpa using ih))
      | act | omega => trivial
    | @meetR s Γ a b d e ih ij =>
      cases s with
      | malc => simpa [embed] using (Derives.meetR ih ij)
      | act | omega => trivial
    | @joinL s Γ Δ a b c d e ih ij =>
      cases s with
      | malc =>
        simpa [embed] using
          (Derives.joinL (s := .omega) (Γ := Γ.map embed) (Δ := Δ.map embed) (by simpa using ih)
            (by simpa using ij))
      | act | omega => trivial
    | @joinR₁ s Γ a b d ih =>
      cases s with
      | malc => simpa [embed] using (Derives.joinR₁ (b := embed b) ih)
      | act | omega => trivial
    | @joinR₂ s Γ a b d ih =>
      cases s with
      | malc => simpa [embed] using (Derives.joinR₂ (a := embed a) ih)
      | act | omega => trivial
    | cut _ _ _ _ | starL _ _ _ _ | starR₀ | starR _ _ _ _ | omegaL _ _ | omegaR _ _ => trivial
  exact general h

private theorem omega_erase {V : Type u} {Γ : List (Formula V true)} {a : Formula V true}
    (h : Derives .omega Γ a) (hΓ : ∀ b ∈ Γ, starFree b) (ha : starFree a) :
    Derives .malc (Γ.map erase) (erase a) := by
  have general {s : System} {Γ : List (Formula V s.hasStar)} {a}
      (h : Derives s Γ a) :
      (match s with
      | .omega => (∀ b ∈ Γ, starFree b) → starFree a → Derives .malc (Γ.map erase) (erase a)
      | _ => True) := by
    induction h with
    | @ax s a =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        exact .ax _
    | @zeroL s Γ Δ c =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simpa [erase] using
          (Derives.zeroL (s := .malc) (Γ := Γ.map erase) (Δ := Δ.map erase) (c := erase c))
    | @oneR s =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        exact .oneR
    | @oneL s Γ Δ c d ih =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, starFree] at hg hc
        simpa [erase] using
          (Derives.oneL (s := .malc) (Γ := Γ.map erase) (Δ := Δ.map erase)
            (by simpa using (ih (by simp_all [or_imp]) (by simp_all))))
    | @mulL s Γ Δ a b c d ih =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, starFree] at hg hc
        simpa [erase] using
          (Derives.mulL (s := .malc) (Γ := Γ.map erase) (Δ := Δ.map erase)
            (by simpa using (ih (by simp_all [or_imp]) (by simp_all))))
    | @mulR s Γ Δ a b d e ih ij =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [List.mem_append, or_imp, forall_and, starFree] at hg hc
        simpa [erase] using
          (Derives.mulR (s := .malc) (by simpa using (ih (by simp_all) (by simp_all)))
            (by simpa using (ij (by simp_all) (by simp_all))))
    | @underL s Γ Δ P a b c d e ih ij =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, starFree] at hg hc
        simpa [erase] using
          (Derives.underL (s := .malc) (Γ := Γ.map erase) (Δ := Δ.map erase)
            (by simpa using (ih (by simp_all [or_imp]) (by simp_all)))
            (by simpa using (ij (by simp_all [or_imp]) (by simp_all))))
    | @underR s P a b d ih =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [starFree] at hg hc
        simpa [erase] using
          (Derives.underR (s := .malc) (by simpa using (ih (by simp_all [or_imp]) (by simp_all))))
    | @overL s Γ Δ P a b c d e ih ij =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, starFree] at hg hc
        simpa [erase] using
          (Derives.overL (s := .malc) (Γ := Γ.map erase) (Δ := Δ.map erase)
            (by simpa using (ih (by simp_all [or_imp]) (by simp_all)))
            (by simpa using (ij (by simp_all [or_imp]) (by simp_all))))
    | @overR s P a b d ih =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [starFree] at hg hc
        simpa [erase] using
          (Derives.overR (s := .malc) (by simpa using (ih (by simp_all [or_imp]) (by simp_all))))
    | @meetL₁ s Γ Δ a b c d ih =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, starFree] at hg hc
        simpa [erase] using
          (Derives.meetL₁ (s := .malc) (Γ := Γ.map erase) (Δ := Δ.map erase) (b := erase b)
            (by simpa using (ih (by simp_all [or_imp]) (by simp_all))))
    | @meetL₂ s Γ Δ a b c d ih =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, starFree] at hg hc
        simpa [erase] using
          (Derives.meetL₂ (s := .malc) (Γ := Γ.map erase) (Δ := Δ.map erase) (a := erase a)
            (by simpa using (ih (by simp_all [or_imp]) (by simp_all))))
    | @meetR s Γ a b d e ih ij =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [starFree] at hg hc
        simpa [erase] using
          (Derives.meetR (s := .malc) (by simpa using (ih (by simp_all) (by simp_all)))
            (by simpa using (ij (by simp_all) (by simp_all))))
    | @joinL s Γ Δ a b c d e ih ij =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [List.mem_append, List.mem_cons, or_imp, forall_and, forall_eq, starFree] at hg hc
        simpa [erase] using
          (Derives.joinL (s := .malc) (Γ := Γ.map erase) (Δ := Δ.map erase)
            (by simpa using (ih (by simp_all [or_imp]) (by simp_all)))
            (by simpa using (ij (by simp_all [or_imp]) (by simp_all))))
    | @joinR₁ s Γ a b d ih =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [starFree] at hg hc
        simpa [erase] using
          (Derives.joinR₁ (s := .malc) (b := erase b)
            (by simpa using (ih (by simp_all) (by simp_all))))
    | @joinR₂ s Γ a b d ih =>
      cases s with
      | malc | act => trivial
      | omega =>
        intro hg hc
        simp only [starFree] at hg hc
        simpa [erase] using
          (Derives.joinR₂ (s := .malc) (a := erase a)
            (by simpa using (ih (by simp_all) (by simp_all))))
    | cut _ _ _ _ | starL _ _ _ _ | starR₀ | starR _ _ _ _ => trivial
    | @omegaL Γ Δ a c d ih => exact fun hg _ => False.elim (hg a.star (by simp))
    | @omegaR blocks a d ih => exact fun _ hc => False.elim hc
  exact general h hΓ ha

private theorem cut_admissible {V : Type u} {s : System}
    {Γ Δ P : List (Formula V s.hasStar)} {a c : Formula V s.hasStar}
    (h : Derives s P a) (j : Derives s (Γ ++ a :: Δ) c) :
    Derives s (Γ ++ P ++ Δ) c := by
  cases s with
  | act => exact .cut h j
  | omega => exact omega_cut h j
  | malc =>
    have d := omega_cut (Γ := Γ.map embed) (Δ := Δ.map embed) (malc_embed h)
      (by simpa using malc_embed j)
    have e := omega_erase d (by
      intro b hb
      simp only [List.mem_append] at hb
      rcases hb with (hb | hb) | hb <;>
        rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩ <;>
        exact starFree_embed x) (starFree_embed c)
    simpa [List.map_map, Function.comp_def, erase_embed] using e

private structure Syn (V : Type u) (s : System) where
  val : Formula V s.hasStar

private instance synPreorder {V : Type u} {s : System} : Preorder (Syn V s) where
  le a b := Derives s [a.val] b.val
  le_refl a := .ax a.val
  le_trans a b c h j := by
    simpa using cut_admissible (Γ := []) (Δ := []) h j

private abbrev Alg (V : Type u) (s : System) := Antisymmetrization (Syn V s) (· ≤ ·)

private def cls {V : Type u} {s : System} (a : Formula V s.hasStar) : Alg V s :=
  toAntisymmetrization (· ≤ ·) ⟨a⟩

private theorem cls_eq {V : Type u} {s : System} {a b : Formula V s.hasStar}
    (h : Derives s [a] b) (j : Derives s [b] a) : cls a = cls b :=
  le_antisymm h j

private theorem mul_mono {V : Type u} {s : System} {a b c d : Formula V s.hasStar}
    (h : Derives s [a] c) (j : Derives s [b] d) :
    Derives s [a.mul b] (c.mul d) := by
  simpa using
    (Derives.mulL (Γ := []) (Δ := []) (a := a) (b := b) (Derives.mulR (Γ := [a]) (Δ := [b]) h j))

private theorem under_mono {V : Type u} {s : System} {a b c d : Formula V s.hasStar}
    (h : Derives s [c] a) (j : Derives s [b] d) :
    Derives s [a.under b] (c.under d) := by
  apply Derives.underR
  simpa using (Derives.underL (Γ := []) (Δ := []) h j)

private theorem over_mono {V : Type u} {s : System} {a b c d : Formula V s.hasStar}
    (h : Derives s [a] c) (j : Derives s [d] b) :
    Derives s [a.over b] (c.over d) := by
  apply Derives.overR
  simpa using (Derives.overL (Γ := []) (Δ := []) j h)

private theorem meet_mono {V : Type u} {s : System} {a b c d : Formula V s.hasStar}
    (h : Derives s [a] c) (j : Derives s [b] d) :
    Derives s [a.meet b] (c.meet d) := by
  exact .meetR (by simpa using (Derives.meetL₁ (Γ := []) (Δ := []) h))
    (by simpa using (Derives.meetL₂ (Γ := []) (Δ := []) j))

private theorem join_mono {V : Type u} {s : System} {a b c d : Formula V s.hasStar}
    (h : Derives s [a] c) (j : Derives s [b] d) :
    Derives s [a.join b] (c.join d) := by
  simpa using (Derives.joinL (Γ := []) (Δ := []) (Derives.joinR₁ h) (Derives.joinR₂ j))

private def liftBin {V : Type u} {s : System}
    (f : Formula V s.hasStar → Formula V s.hasStar → Formula V s.hasStar)
    (hf : ∀ a b c d, (Derives s [a] c ∧ Derives s [c] a) →
      (Derives s [b] d ∧ Derives s [d] b) →
      Derives s [f a b] (f c d) ∧ Derives s [f c d] (f a b)) : Alg V s → Alg V s → Alg V s :=
  Quotient.lift₂ (fun a b : Syn V s => cls (f a.val b.val))
    (fun a b c d h j => cls_eq (hf a.val b.val c.val d.val h j).1
      (hf a.val b.val c.val d.val h j).2)

private instance algMul {V : Type u} {s : System} : Mul (Alg V s) where
  mul := liftBin Formula.mul (fun _ _ _ _ h j => ⟨mul_mono h.1 j.1, mul_mono h.2 j.2⟩)

private instance algOne {V : Type u} {s : System} : One (Alg V s) := ⟨cls .one⟩

private theorem cls_mul {V : Type u} {s : System} (a b : Formula V s.hasStar) :
    cls a * cls b = cls (a.mul b) := rfl

private instance algMonoid {V : Type u} {s : System} : Monoid (Alg V s) where
  mul_assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    apply cls_eq
    · apply Derives.mulL (Γ := []) (Δ := [])
      apply Derives.mulL (Γ := []) (Δ := [c.val])
      simpa using (Derives.mulR (.ax a.val) (Derives.mulR (.ax b.val) (.ax c.val)))
    · apply Derives.mulL (Γ := []) (Δ := [])
      apply Derives.mulL (Γ := [a.val]) (Δ := [])
      simpa using (Derives.mulR (Derives.mulR (.ax a.val) (.ax b.val)) (.ax c.val))
  one_mul x := by
    refine Quotient.inductionOn x ?_
    intro a
    apply cls_eq
    · apply Derives.mulL (Γ := []) (Δ := [])
      simpa using (Derives.oneL (Γ := []) (Δ := [a.val]) (.ax a.val))
    · simpa using (Derives.mulR (Derives.oneR (s := s)) (.ax a.val))
  mul_one x := by
    refine Quotient.inductionOn x ?_
    intro a
    apply cls_eq
    · apply Derives.mulL (Γ := []) (Δ := [])
      simpa using (Derives.oneL (Γ := [a.val]) (Δ := []) (.ax a.val))
    · simpa using (Derives.mulR (.ax a.val) (Derives.oneR (s := s)))

private instance algInf {V : Type u} {s : System} : Min (Alg V s) where
  min := liftBin Formula.meet (fun _ _ _ _ h j => ⟨meet_mono h.1 j.1, meet_mono h.2 j.2⟩)

private instance algSup {V : Type u} {s : System} : Max (Alg V s) where
  max := liftBin Formula.join (fun _ _ _ _ h j => ⟨join_mono h.1 j.1, join_mono h.2 j.2⟩)

private instance algLattice {V : Type u} {s : System} : Lattice (Alg V s) where
  inf := (· ⊓ ·)
  sup := (· ⊔ ·)
  inf_le_left x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Derives s [a.val.meet b.val] a.val
    simpa using (Derives.meetL₁ (s := s) (Γ := []) (Δ := []) (.ax a.val))
  inf_le_right x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    change Derives s [a.val.meet b.val] b.val
    simpa using (Derives.meetL₂ (s := s) (Γ := []) (Δ := []) (.ax b.val))
  le_inf x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c h j
    exact Derives.meetR h j
  le_sup_left x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact Derives.joinR₁ (.ax a.val)
  le_sup_right x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact Derives.joinR₂ (.ax b.val)
  sup_le x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c h j
    change Derives s [a.val.join b.val] c.val
    simpa using (Derives.joinL (Γ := []) (Δ := []) h j)

private instance algBot {V : Type u} {s : System} : OrderBot (Alg V s) where
  bot := cls .zero
  bot_le x := by
    refine Quotient.inductionOn x ?_
    intro a
    change Derives s [Formula.zero] a.val
    simpa using (Derives.zeroL (s := s) (Γ := []) (Δ := []) (c := a.val))

private def algUnder {V : Type u} {s : System} : Alg V s → Alg V s → Alg V s :=
  liftBin Formula.under (fun _ _ _ _ h j => ⟨under_mono h.2 j.1, under_mono h.1 j.2⟩)

private def algOver {V : Type u} {s : System} : Alg V s → Alg V s → Alg V s :=
  liftBin Formula.over (fun _ _ _ _ h j => ⟨over_mono h.1 j.2, over_mono h.2 j.1⟩)

private theorem mul_context {V : Type u} {s : System} {a b c : Formula V s.hasStar}
    (h : Derives s [a.mul b] c) : Derives s [a, b] c := by
  simpa using cut_admissible (Γ := []) (Δ := []) (Derives.mulR (.ax a) (.ax b)) h

private instance algResiduation {V : Type u} {s : System} : Residuation (Alg V s) where
  under := algUnder
  over := algOver
  under_iff x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    constructor
    · intro h
      exact Derives.underR (mul_context h)
    · intro h
      apply Derives.mulL (Γ := []) (Δ := [])
      exact cut_admissible (Γ := [a.val]) (Δ := []) h
        (by simpa using (Derives.underL (Γ := []) (Δ := []) (.ax a.val) (.ax c.val)))
  over_iff x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    constructor
    · intro h
      exact Derives.overR (mul_context h)
    · intro h
      apply Derives.mulL (Γ := []) (Δ := [])
      simpa using cut_admissible (Γ := []) (Δ := [b.val]) h
        (by simpa using (Derives.overL (Γ := []) (Δ := []) (.ax b.val) (.ax c.val)))

private def prodFormula {V : Type u} {i : Bool} : List (Formula V i) → Formula V i
  | [] => .one
  | a :: Γ => a.mul (prodFormula Γ)

private theorem prod_derives {V : Type u} {s : System} (Γ : List (Formula V s.hasStar)) :
    Derives s Γ (prodFormula Γ) := by
  induction Γ with
  | nil => exact .oneR
  | cons a Γ ih => simpa [prodFormula] using (Derives.mulR (.ax a) ih)

private theorem pack_context {V : Type u} {s : System} (P : List (Formula V s.hasStar))
    {Γ Δ : List (Formula V s.hasStar)} {c : Formula V s.hasStar}
    (h : Derives s (Γ ++ P ++ Δ) c) : Derives s (Γ ++ prodFormula P :: Δ) c := by
  induction P generalizing Γ with
  | nil => simpa [prodFormula] using (Derives.oneL (Γ := Γ) (Δ := Δ) (by simpa using h))
  | cons a P ih =>
    have j := ih (Γ := Γ ++ [a]) (by simpa [List.append_assoc] using h)
    simpa [prodFormula] using
      (Derives.mulL (Γ := Γ) (Δ := Δ) (by simpa [List.append_assoc] using j))

private theorem pack {V : Type u} {s : System} {Γ : List (Formula V s.hasStar)}
    {c : Formula V s.hasStar} (h : Derives s Γ c) : Derives s [prodFormula Γ] c := by
  simpa using pack_context Γ (Γ := []) (Δ := []) (by simpa using h)

private theorem prod_cls {V : Type u} {s : System} (Γ : List (Formula V s.hasStar)) :
    cls (prodFormula Γ) = (Γ.map (cls (s := s))).prod := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    simpa only [prodFormula, List.map_cons, List.prod_cons, ← cls_mul] using
      congrArg (cls a * ·) ih

private theorem act_star_mono {V : Type u} {a b : Formula V true}
    (h : Derives .act [a] b) : Derives .act [a.star] b.star := by
  apply Derives.starL Derives.starR₀
  simpa using (Derives.starR h (Derives.ax (s := .act) b.star))

private theorem omega_finite {V : Type u} {a b : Formula V true}
    (h : Derives .omega [a] b) (n : ℕ) : Derives .omega (List.replicate n a) b.star := by
  have j := Derives.omegaR (blocks := List.replicate n [a]) (a := b) (by
    intro P hP
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hP
    exact h)
  simpa using j

private theorem omega_star_mono {V : Type u} {a b : Formula V true}
    (h : Derives .omega [a] b) : Derives .omega [a.star] b.star := by
  apply Derives.omegaL (Γ := []) (Δ := [])
  intro n
  simpa using omega_finite h n

private def actStar {V : Type u} : Alg V .act → Alg V .act :=
  Quotient.lift (fun a : Syn V .act => cls a.val.star)
    (fun _ _ h => cls_eq (act_star_mono h.1) (act_star_mono h.2))

private def omegaStar {V : Type u} : Alg V .omega → Alg V .omega :=
  Quotient.lift (fun a : Syn V .omega => cls a.val.star)
    (fun _ _ h => cls_eq (omega_star_mono h.1) (omega_star_mono h.2))

private theorem act_model {V : Type u} : IsActionStar (actStar (V := V)) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  constructor
  · constructor
    · change Derives .act [.one] a.val.star
      simpa using (Derives.oneL (Γ := []) (Δ := []) (Derives.starR₀ (a := a.val)))
    · change Derives .act [a.val.mul a.val.star] a.val.star
      apply Derives.mulL (Γ := []) (Δ := [])
      simpa using (Derives.starR (Derives.ax (s := .act) a.val) (Derives.ax (s := .act) a.val.star))
  · intro y
    refine Quotient.inductionOn y ?_
    intro b hb
    change Derives .act [a.val.star] b.val
    apply Derives.starL
    · simpa using cut_admissible (Γ := []) (Δ := []) (Derives.oneR (s := .act)) hb.1
    · exact mul_context hb.2

private theorem omega_continuous {V : Type u} : StarContinuous (omegaStar (V := V)) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  constructor
  · rintro _ ⟨n, rfl⟩
    have h := pack (omega_finite (.ax a.val) n)
    change cls a.val ^ n ≤ cls a.val.star
    have j : cls (prodFormula (List.replicate n a.val)) ≤ cls a.val.star := h
    simpa only [prod_cls, List.map_replicate, List.prod_replicate] using j
  · intro y
    refine Quotient.inductionOn y ?_
    intro b hb
    change Derives .omega [a.val.star] b.val
    apply Derives.omegaL (Γ := []) (Δ := [])
    intro n
    have h : Derives .omega [prodFormula (List.replicate n a.val)] b.val := by
      have j : cls a.val ^ n ≤ cls b.val := hb ⟨n, rfl⟩
      change cls (prodFormula (List.replicate n a.val)) ≤ cls b.val
      simpa only [prod_cls, List.map_replicate, List.prod_replicate] using j
    simpa using cut_admissible (Γ := []) (Δ := []) (prod_derives (List.replicate n a.val)) h

private theorem continuous_action {B : Type u} [Monoid B] [Lattice B] [OrderBot B]
    [Residuation B] {k : B → B} (h : StarContinuous k) : IsActionStar k := by
  intro a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa using (h a).1 ⟨0, rfl⟩
  · have j : a * k a * 1 ≤ k a := (h.contextual a a 1).2 (by
      rintro _ ⟨n, rfl⟩
      simpa [pow_succ'] using (h a).1 ⟨n + 1, rfl⟩)
    simpa using j
  · intro b hb
    apply (h a).2
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simpa using hb.1
    | succ n ih =>
      change a ^ (n + 1) ≤ b
      rw [pow_succ']
      exact ((GaloisConnection.monotone_l (fun x y => Residuation.under_iff a x y)) ih).trans hb.2

private def algStar {V : Type u} : (s : System) → StarOp (Alg V s) s.hasStar
  | .malc => PUnit.unit
  | .act => actStar
  | .omega => omegaStar

private theorem alg_model {V : Type u} (s : System) : s.models (algStar (V := V) s) := by
  cases s with
  | malc => trivial
  | act => exact act_model
  | omega => exact ⟨continuous_action omega_continuous, omega_continuous⟩

private theorem eval_malc {V : Type u} : (a : Formula V false) →
    a.eval (fun x => cls (s := .malc) (.var x)) (algStar .malc) = cls a
  | .var _ | .zero | .one => rfl
  | .mul a b | .under a b | .over a b | .meet a b | .join a b => by
    rw [Formula.eval, eval_malc a, eval_malc b]
    rfl

private theorem eval_act {V : Type u} : (a : Formula V true) →
    a.eval (fun x => cls (s := .act) (.var x)) (algStar .act) = cls a
  | .var _ | .zero | .one => rfl
  | .mul a b | .under a b | .over a b | .meet a b | .join a b => by
    rw [Formula.eval, eval_act a, eval_act b]
    rfl
  | .star a => by
    rw [Formula.eval, eval_act a]
    rfl

private theorem eval_omega {V : Type u} : (a : Formula V true) →
    a.eval (fun x => cls (s := .omega) (.var x)) (algStar .omega) = cls a
  | .var _ | .zero | .one => rfl
  | .mul a b | .under a b | .over a b | .meet a b | .join a b => by
    rw [Formula.eval, eval_omega a, eval_omega b]
    rfl
  | .star a => by
    rw [Formula.eval, eval_omega a]
    rfl

private theorem eval_cls {V : Type u} (s : System) (a : Formula V s.hasStar) :
    a.eval (fun x => cls (.var x)) (algStar s) = cls a := by
  cases s with
  | malc => exact eval_malc a
  | act => exact eval_act a
  | omega => exact eval_omega a

private theorem context_cls {V : Type u} {s : System} (Γ : List (Formula V s.hasStar)) :
    contextValue (fun x => cls (.var x)) (algStar s) Γ = cls (prodFormula Γ) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    change a.eval _ _ * contextValue _ _ Γ = cls (a.mul (prodFormula Γ))
    rw [eval_cls, ih]
    rfl

variable {V : Type u}

/-- **Completeness.** Let `s` be MALC, ACT, or ACTω. If the ordered product of `Γ` is at most
`a`'s value under every valuation in every `s`-model whose carrier is in the universe of variables
`V`, then `Γ ⊢ a` has a derivation in `s`. The empty product is `1`. The model classes are,
respectively, residuated lattices with bottom and monoid unit, action lattices, and star-continuous
action lattices. Kuznetsov, “Action Logic is Undecidable”, §1.2, p. 5 (Lindenbaum–Tarski). -/
public theorem complete {s : System} {Γ : List (Formula V s.hasStar)} {a} :
    Valid.{u, u} s Γ a → Derives s Γ a := by
  intro h
  have j := h (Alg V s) (algStar s) (alg_model s) (fun x => cls (.var x))
  rw [context_cls, eval_cls] at j
  simpa using cut_admissible (Γ := []) (Δ := []) (prod_derives Γ) j

/-- **Syntactic inclusion of ACT in ACTω.** For every sequent in their common language, if
`Γ ⊢ a` is derivable in ACT, then the same sequent is derivable in ACTω. This direction follows
from ACT soundness, restriction to star-continuous action lattices, and ACTω completeness;
it does not assert the converse. Kuznetsov, “Action Logic is Undecidable”, §1.1, p. 3 (model
classes), and §1.2, p. 5 (soundness and completeness). -/
public theorem act_subset_omega {Γ : List (Formula V true)} {a} :
    Derives .act Γ a → Derives .omega Γ a :=
  fun d => complete (Valid.omega_of_act (Derives.sound d))

end MathlibExt.ActionLogic
