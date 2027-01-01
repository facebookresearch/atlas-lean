/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.LambdaCalculus.FOmega.ErasureSyntax
public import CSLibExt.Languages.LambdaCalculus.FOmega.TypeNormalization
public import CSLibExt.Languages.LambdaCalculus.SystemF.FullReduction
public import Cslib.Foundations.Relation.Termination

/-! # Full β-reduction of Fω terms

Term redexes survive erasure. Contracting a type abstraction disappears under erasure
but removes two term nodes. A step inside a type annotation need not decrease the size
of that type, so the last component of the termination argument uses `Ty.stronglyNormalizing`.
-/

namespace Cslib.Languages.LambdaCalculus.FOmega.FullNormalization

/-- One unrestricted term or type β-contraction in a scoped Fω term, at any depth.
This includes both sides of applications, both binders, lambda annotations and type arguments. -/
public inductive Beta : {Δ : List Kind} → {m : Nat} → Tm Δ m → Tm Δ m → Prop where
  | beta {Δ m A} (b : Tm Δ (m + 1)) (a : Tm Δ m) :
      Beta (.app (.lam A b) a) (b.instantiate a)
  | tybeta {Δ m κ} (b : Tm (κ :: Δ) m) (a : Ty Δ κ) :
      Beta (.tapp (.tabs b) a) (b.tySubst (Ty.single a))
  | lam {Δ m b c} (A : Ty Δ .star) (h : Beta (m := m + 1) (Δ := Δ) b c) :
      Beta (m := m) (.lam A b) (.lam A c)
  | lamAnn {Δ m A B} (b : Tm Δ (m + 1)) (h : Ty.Step A B) :
      Beta (m := m) (.lam A b) (.lam B b)
  | left {Δ m f g} (h : Beta f g) (a : Tm Δ m) : Beta (.app f a) (.app g a)
  | right {Δ m a b} (f : Tm Δ m) (h : Beta a b) : Beta (.app f a) (.app f b)
  | tabs {Δ m κ b c} (h : Beta (Δ := κ :: Δ) (m := m) b c) : Beta (.tabs b) (.tabs c)
  | tapp {Δ m κ f g} (h : Beta (m := m) f g) (a : Ty Δ κ) : Beta (.tapp f a) (.tapp g a)
  | tappAnn {Δ m κ} (f : Tm Δ m) {a b : Ty Δ κ} (h : Ty.Step a b) :
      Beta (.tapp f a) (.tapp f b)

/-- A single step confined to an annotation or type argument. -/
private inductive Ann : {Δ : List Kind} → {m : Nat} → Tm Δ m → Tm Δ m → Prop where
  | lam {Δ m b c} (A : Ty Δ .star) (h : Ann (m := m + 1) (Δ := Δ) b c) :
      Ann (m := m) (.lam A b) (.lam A c)
  | lamAnn {Δ m A B} (b : Tm Δ (m + 1)) (h : Ty.Step A B) :
      Ann (m := m) (.lam A b) (.lam B b)
  | left {Δ m f g} (h : Ann f g) (a : Tm Δ m) : Ann (.app f a) (.app g a)
  | right {Δ m a b} (f : Tm Δ m) (h : Ann a b) : Ann (.app f a) (.app f b)
  | tabs {Δ m κ b c} (h : Ann (Δ := κ :: Δ) (m := m) b c) : Ann (.tabs b) (.tabs c)
  | tapp {Δ m κ f g} (h : Ann (m := m) f g) (a : Ty Δ κ) : Ann (.tapp f a) (.tapp g a)
  | tappAnn {Δ m κ} (f : Tm Δ m) {a b : Ty Δ κ} (h : Ty.Step a b) :
      Ann (.tapp f a) (.tapp f b)

variable {Δ : List Kind} {m : Nat}

private theorem ann_sn (t : Tm Δ m) : Relation.SN Ann t := by
  induction t with
  | var => exact Relation.SN.intro fun _ h => by cases h
  | lam A b hb =>
    induction hb generalizing A with
    | intro b _ ihb =>
      induction Ty.stronglyNormalizing A with
      | intro A _ ihA =>
        apply Relation.SN.intro
        intro u h
        cases h with
        | lam _ hs => exact ihb _ hs _
        | lamAnn _ hs => exact ihA _ hs
  | app f a hf ha =>
    induction hf generalizing a with
    | intro f _ ihf =>
      induction ha with
      | intro a hnext iha =>
        apply Relation.SN.intro
        intro u h
        cases h with
        | left hs _ => exact ihf _ hs _ (Relation.SN.intro hnext)
        | right _ hs => exact iha _ hs
  | tabs b hb =>
    induction hb with
    | intro b _ ih =>
      apply Relation.SN.intro
      intro u h
      cases h with
      | tabs hs => exact ih _ hs
  | tapp f A hf =>
    induction hf generalizing A with
    | intro f _ ihf =>
      induction Ty.stronglyNormalizing A with
      | intro A _ ihA =>
        apply Relation.SN.intro
        intro u h
        cases h with
        | tapp hs _ => exact ihf _ hs _
        | tappAnn _ hs => exact ihA _ hs

/-- Count term constructors, ignoring the types they carry. -/
private def nodes : {Δ : List Kind} → {m : Nat} → Tm Δ m → Nat
  | _, _, .var _ => 1
  | _, _, .lam _ b | _, _, .tabs b => nodes b + 1
  | _, _, .app f a => nodes f + nodes a + 1
  | _, _, .tapp f _ => nodes f + 1

private theorem nodes_tySubst {Ε : List Kind} (t : Tm Δ m) (σ : Ty.Sub Δ Ε) :
    nodes (t.tySubst σ) = nodes t := by
  induction t generalizing Ε <;> simp_all [nodes]

-- Either erasure sees a step, a type redex removes term nodes, or only an annotation moves.
private theorem classify {t u : Tm Δ m} (h : Beta t u) :
    SystemF.FullStep t.eraseSyntax u.eraseSyntax ∨
      t.eraseSyntax = u.eraseSyntax ∧ (nodes u < nodes t ∨ nodes u = nodes t ∧ Ann t u) := by
  induction h with
  | beta b a =>
    rw [Tm.eraseSyntax_instantiate]
    exact .inl .beta
  | tybeta b a =>
    refine .inr ⟨(Tm.eraseSyntax_tySubst (Ty.single a) b).symm, .inl ?_⟩
    rw [nodes_tySubst, nodes, nodes]
    exact Nat.lt_add_of_pos_right (by decide : 0 < 2)
  | lamAnn b h => exact .inr ⟨rfl, .inr ⟨rfl, .lamAnn b h⟩⟩
  | tappAnn f h => exact .inr ⟨rfl, .inr ⟨rfl, .tappAnn f h⟩⟩
  | lam A _ ih =>
    rcases ih with hs | ⟨he, h⟩
    · exact .inl (.lam hs)
    refine .inr ⟨congrArg (SystemF.Tm.lam _) he, ?_⟩
    rcases h with hl | ⟨hn, ha⟩
    · exact .inl (Nat.succ_lt_succ hl)
    · exact .inr ⟨congrArg Nat.succ hn, .lam A ha⟩
  | left _ a ih =>
    rcases ih with hs | ⟨he, h⟩
    · exact .inl (.appFun hs)
    refine .inr ⟨congrArg (fun f => SystemF.Tm.app f a.eraseSyntax) he, ?_⟩
    rcases h with hl | ⟨hn, ha⟩
    · exact .inl (Nat.succ_lt_succ (Nat.add_lt_add_right hl _))
    · exact .inr ⟨congrArg (fun n => n + nodes a + 1) hn, .left ha a⟩
  | right f _ ih =>
    rcases ih with hs | ⟨he, h⟩
    · exact .inl (.appArg hs)
    refine .inr ⟨congrArg (SystemF.Tm.app f.eraseSyntax) he, ?_⟩
    rcases h with hl | ⟨hn, ha⟩
    · exact .inl (Nat.succ_lt_succ (Nat.add_lt_add_left hl _))
    · exact .inr ⟨congrArg (fun n => nodes f + n + 1) hn, .right f ha⟩
  | tabs _ ih =>
    rcases ih with hs | ⟨he, h⟩
    · exact .inl hs
    refine .inr ⟨he, ?_⟩
    rcases h with hl | ⟨hn, ha⟩
    · exact .inl (Nat.succ_lt_succ hl)
    · exact .inr ⟨congrArg Nat.succ hn, .tabs ha⟩
  | tapp _ a ih =>
    rcases ih with hs | ⟨he, h⟩
    · exact .inl hs
    refine .inr ⟨he, ?_⟩
    rcases h with hl | ⟨hn, ha⟩
    · exact .inl (Nat.succ_lt_succ hl)
    · exact .inr ⟨congrArg Nat.succ hn, .tapp ha a⟩

/-- A scoped Fω term is strongly normalizing for full β-reduction if its erasure is
strongly normalizing for `SystemF.FullStep`. No typing assumption is needed. -/
public theorem sn_of_eraseSyntax {t : Tm Δ m} (h : Relation.SN SystemF.FullStep t.eraseSyntax) :
    Relation.SN Beta t := by
  -- `Prod.lexAccessible` allows an arbitrary reset of all later components.
  let rank (s : Tm Δ m) := (s.eraseSyntax, nodes s, s)
  have acc := Prod.lexAccessible h (fun p : Nat × Tm Δ m =>
    Prod.lexAccessible (Nat.lt_wfRel.wf.apply p.1) ann_sn p.2) (nodes t, t)
  refine Subrelation.accessible ?_ (InvImage.accessible rank acc)
  intro u v hstep
  change Prod.Lex _ _ (u.eraseSyntax, nodes u, u) (v.eraseSyntax, nodes v, v)
  rcases classify hstep with hs | ⟨he, hsize | ⟨hsize, ha⟩⟩
  · exact .left _ _ hs
  · rw [he]
    exact .right _ (.left _ _ hsize)
  · rw [he, hsize]
    exact .right _ (.right _ ha)

end Cslib.Languages.LambdaCalculus.FOmega.FullNormalization
