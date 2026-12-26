/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.PCF.ContextualEquivalence

/-!
# Milner's context lemma for PCF

Contextual approximation of PCF terms (`Tm.CtxApprox`: every closed program context of ground
type that computes a numeral with the first term computes the same numeral with the second) is
characterized by much simpler experiments: substitute closed terms for the free variables, then
apply the result to closed arguments until it has the ground type. The characterization still
quantifies over all closing substitutions and all closed arguments; it is not a decision
procedure. This is Milner's context lemma (R. Milner, *Fully abstract models of typed
λ-calculi*, TCS 4, 1977, the "First Context Lemma").

The proof adapts A. M. Pitts, *Denotational Semantics*, lecture notes, University of
Cambridge, §7.3 "Extensionality": the contextual preorder (Slide 67) is formal approximation by
the denotation (Slide 68), and it is extensional (Slide 69). Those slides treat closed terms of
a PCF with both `nat` and `bool`; here the result is proved for the `nat`-only PCF of this
library and extended to open terms by closing substitutions (the CIU form). Pitts' property (21)
is stated with contextual approximation; here it is used with applicative approximation. Only
the first term is interpreted in the denotational characterization, so it is not full
abstraction. Observation is the existing `Tm.CtxApprox` at the single ground type `nat`, and
formal approximation is the existing `Tm.Approx`.

* `Tm.AppApprox`: applicative approximation of closed terms; `Tm.CIUApprox`: applicative
  approximation of every closed instance of two open terms.
* `Tm.approx_of_approx_appApprox`: formal approximation is closed under applicative
  approximation of the term (an applicative form of Pitts' property (21)).
* `Tm.ctxApprox_iff_ciuApprox`: the context lemma for open terms; `Tm.ctxApprox_iff_appApprox`
  for closed terms; `Tm.ctxEquiv_iff_mutual_ciuApprox` for contextual equivalence, which needs
  CIU approximation in both directions.
* `Tm.ctxApprox_iff_approx_denote`: a closed term contextually approximates another exactly
  when its denotation formally approximates the other (Slide 68).
* `Tm.ctxApprox_nat_iff`, `Tm.ctxApprox_arr_iff`: extensionality at the ground type and at
  function types (Slide 69).
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.PCF

open scoped CslibStlc

namespace Tm

/-- **Applicative approximation of closed PCF terms.** For each PCF type $A$, the relation
"$M$ applicatively approximates $N$" between closed terms $M$ and $N$ of type $A$ is defined by
recursion on $A$. At the ground type of natural numbers, $M$ applicatively approximates $N$ when,
for every natural number $n$, if $M$ evaluates to the numeral $n$ then so does $N$. At a
function type $A \to B$, $M$ applicatively approximates $N$ when, for every closed term $P$ of
type $A$, the application $M\,P$ applicatively approximates $N\,P$ at type $B$. Evaluation is
big-step call-by-name evaluation. -/
def AppApprox : (A : Ty) → Tm [] A → Tm [] A → Prop
  | .base _, M, N => ∀ n : ℕ, Eval M (numeral n) → Eval N (numeral n)
  | .arr A B, M, N => ∀ P : Tm [] A, AppApprox B (.app M P) (.app N P)

/-- **Applicative approximation of every closed instance.** For PCF terms $t$ and $u$ of type
$A$ in typing context $\Gamma$, $t$ approximates $u$ on closed instances when, for every
substitution $\sigma$ of closed terms for the variables of $\Gamma$, the closed term $t\sigma$
applicatively approximates the closed term $u\sigma$ at type $A$. -/
def CIUApprox {Γ : List Ty} {A : Ty} (t u : Tm Γ A) : Prop :=
  ∀ σ : Sub Γ [], AppApprox A (subst σ t) (subst σ u)

/-- **Formal approximation is closed under applicative approximation.** For every PCF type $A$,
every element $d$ of the domain of $A$, and all closed terms $M$ and $N$ of type $A$: if $d$
formally approximates $M$ and $M$ applicatively approximates $N$, then $d$ formally approximates
$N$. -/
theorem approx_of_approx_appApprox : ∀ (A : Ty) {d : Ty.dom A} {M N : Tm [] A},
    Approx A d M → AppApprox A M N → Approx A d N := by
  intro A
  induction A with
  | base _ => exact fun hM hMN n hn => hMN n (hM n hn)
  | arr A B _ ihB => exact fun hM hMN d s hds => ihB (hM d s hds) (hMN s)

/-- A substitution of closed terms for the variables of the empty context changes nothing. -/
private theorem subst_closed {A : Ty} (σ : Sub [] []) (M : Tm [] A) : subst σ M = M := by
  rw [subst_congr (σ := σ) (τ := Sub.id) (fun x => nomatch x)]
  exact subst_id M

/-- Contextual approximation of closed terms gives applicative approximation. -/
private theorem appApprox_of_ctxApprox :
    ∀ (A : Ty) {M N : Tm [] A}, CtxApprox M N → AppApprox A M N
  | .base _, _, _, h => fun n hM => h .hole n hM
  | .arr _ B, _, _, h => fun P => appApprox_of_ctxApprox B (h.congr (.appL .hole P))

/-- Evaluation of an application, inverted. -/
private theorem eval_app_iff {A B : Ty} {f : Tm [] (A ⇒ B)} {a : Tm [] A} {v : Tm [] B} :
    Eval (.app f a) v ↔ ∃ body, Eval f (.lam body) ∧ Eval (body.instantiate a) v := by
  constructor
  · intro h
    cases h with
    | app hf hb => exact ⟨_, hf, hb⟩
  · rintro ⟨_, hf, hb⟩
    exact .app hf hb

/-- A β-redex evaluates exactly as its contractum. -/
private theorem eval_beta_iff {A B : Ty} (body : Tm [A] B) (a : Tm [] A) (v : Tm [] B) :
    Eval (.app (.lam body) a) v ↔ Eval (body.instantiate a) v := by
  constructor
  · intro h
    cases h with
    | app hf hb =>
      cases hf
      exact hb
  · exact fun h => .app .lam h

/-- Applicative approximation depends on the left term only through its evaluations. -/
private theorem appApprox_congr_left : ∀ (A : Ty) {M M' N : Tm [] A},
    (∀ v, Eval M v ↔ Eval M' v) → (AppApprox A M N ↔ AppApprox A M' N)
  | .base _, _, _, _, h =>
      ⟨fun hM n h' => hM n ((h _).mpr h'), fun hM n h' => hM n ((h _).mp h')⟩
  | .arr _ B, _, _, _, h => forall_congr' fun _ => appApprox_congr_left B fun _ => by
      rw [eval_app_iff, eval_app_iff]
      exact exists_congr fun _ => and_congr_left' (h _)

/-- Applicative approximation depends on the right term only through its evaluations. -/
private theorem appApprox_congr_right : ∀ (A : Ty) {M N N' : Tm [] A},
    (∀ v, Eval N v ↔ Eval N' v) → (AppApprox A M N ↔ AppApprox A M N')
  | .base _, _, _, _, h =>
      ⟨fun hM n h' => (h _).mp (hM n h'), fun hM n h' => (h _).mpr (hM n h')⟩
  | .arr _ B, _, _, _, h => forall_congr' fun _ => appApprox_congr_right B fun _ => by
      rw [eval_app_iff, eval_app_iff]
      exact exists_congr fun _ => and_congr_left' (h _)

/-- Contextual approximation implies applicative approximation of every closed instance: close
the variables one at a time by abstraction and application. -/
private theorem ciu_of_ctxApprox : ∀ {Γ : List Ty} {A : Ty} {t u : Tm Γ A},
    CtxApprox t u → CIUApprox t u
  | [], A, t, u, h => fun σ => by
      rw [subst_closed σ t, subst_closed σ u]
      exact appApprox_of_ctxApprox A h
  | B :: Γ, A, t, u, h => fun σ => by
      have hσ : ∀ {C} (x : Var (B :: Γ) C), Sub.cons (σ .zero) (fun y => σ y.succ) x = σ x := by
        intro C x
        cases x <;> rfl
      have key := ciu_of_ctxApprox (h.congr (.lam .hole)) (fun y => σ y.succ) (σ .zero)
      rw [Ctx.plug_lam, Ctx.plug_lam, Ctx.plug_hole, Ctx.plug_hole, subst_lam, subst_lam,
        appApprox_congr_left A (eval_beta_iff _ _), appApprox_congr_right A (eval_beta_iff _ _),
        instantiate_subst_lift, instantiate_subst_lift, subst_congr hσ, subst_congr hσ] at key
      exact key

/-- Formal approximation between the denotation of one open term and every closed instance of
another, under every related environment and substitution. -/
private def OApprox {Γ : List Ty} {A : Ty} (t u : Tm Γ A) : Prop :=
  ∀ (η : Env Γ) (σ : Sub Γ []), (∀ {B} (x : Var Γ B), Approx B (Env.lookup x η) (σ x)) →
    Approx A (denote t η) (subst σ u)

/-- Applicative approximation of every closed instance gives formal approximation. -/
private theorem oApprox_of_ciu {Γ : List Ty} {A : Ty} {t u : Tm Γ A} (h : CIUApprox t u) :
    OApprox t u := fun η σ hσ => approx_of_approx_appApprox A (approx_denote t η σ hσ) (h σ)

/-- Formal approximation of open terms is preserved by plugging into a context. -/
private theorem oApprox_plug {Γ : List Ty} {A : Ty} {t u : Tm Γ A} (h : OApprox t u) :
    ∀ {Δ : List Ty} {B : Ty} (C : Ctx Γ A Δ B), OApprox (C.plug t) (C.plug u) := by
  intro Δ B C
  induction C with
  | hole => exact h
  | @lam Δ B C c ih =>
      intro η σ hσ d s hds
      refine approx_expand C (fun v hv => .app .lam hv) ?_
      change Approx C (denote (c.plug t) ((η, d) : Env (B :: Δ)))
        ((subst (Sub.lift σ) (c.plug u)).instantiate s)
      rw [instantiate_subst_lift]
      refine ih ((η, d) : Env (B :: Δ)) (Sub.cons s σ) ?_
      intro E x
      cases x with
      | zero => exact hds
      | succ x => exact hσ x
  | appL c a ih =>
      intro η σ hσ
      exact ih η σ hσ _ _ (approx_denote a η σ hσ)
  | appR f c ih =>
      intro η σ hσ
      exact approx_denote f η σ hσ _ _ (ih η σ hσ)
  | succ c ih =>
      intro η σ hσ n hn
      obtain ⟨m, hm, rfl⟩ := (Part.mem_map_iff Nat.succ).mp hn
      exact .succ (ih η σ hσ m hm)
  | pred c ih =>
      intro η σ hσ n hn
      obtain ⟨m, hm, rfl⟩ := (Part.mem_map_iff Nat.pred).mp hn
      cases m with
      | zero => exact .predZero (ih η σ hσ 0 hm)
      | succ m => exact .predSucc (ih η σ hσ (m + 1) hm)
  | ifzTest c s₁ s₂ ih =>
      intro η σ hσ n hn
      obtain ⟨m, hm, hn'⟩ := Part.mem_bind_iff.mp hn
      cases m with
      | zero =>
          simp only [↓reduceIte] at hn'
          exact .ifzZero (ih η σ hσ 0 hm) (approx_denote s₁ η σ hσ n hn')
      | succ m =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte] at hn'
          exact .ifzSucc (ih η σ hσ (m + 1) hm) (approx_denote s₂ η σ hσ n hn')
  | ifzThen r c s₂ ih =>
      intro η σ hσ n hn
      obtain ⟨m, hm, hn'⟩ := Part.mem_bind_iff.mp hn
      cases m with
      | zero =>
          simp only [↓reduceIte] at hn'
          exact .ifzZero (approx_denote r η σ hσ 0 hm) (ih η σ hσ n hn')
      | succ m =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte] at hn'
          exact .ifzSucc (approx_denote r η σ hσ (m + 1) hm) (approx_denote s₂ η σ hσ n hn')
  | ifzElse r s₁ c ih =>
      intro η σ hσ n hn
      obtain ⟨m, hm, hn'⟩ := Part.mem_bind_iff.mp hn
      cases m with
      | zero =>
          simp only [↓reduceIte] at hn'
          exact .ifzZero (approx_denote r η σ hσ 0 hm) (approx_denote s₁ η σ hσ n hn')
      | succ m =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte] at hn'
          exact .ifzSucc (approx_denote r η σ hσ (m + 1) hm) (ih η σ hσ n hn')
  | @fix Δ B c ih =>
      intro η σ hσ
      change Approx B (OmegaCompletePartialOrder.ContinuousHom.lfp (denote (c.plug t) η))
        (.fix (subst σ (c.plug u)))
      rw [OmegaCompletePartialOrder.ContinuousHom.lfp_def]
      refine approx_ωSup B _
        (OmegaCompletePartialOrder.fixedPoints.iterateChain
          (OmegaCompletePartialOrder.ContinuousHom.toOrderHom (denote (c.plug t) η)) ⊥ bot_le)
        fun k => ?_
      induction k with
      | zero => exact approx_bot B _
      | succ k ihk =>
          change Approx B ((denote (c.plug t) η)^[k + 1] ⊥) _
          rw [Function.iterate_succ_apply']
          exact approx_expand B (fun v hv => .fix hv) (ih η σ hσ _ _ ihk)
  | @rename Δ Δ' B ρ c ih =>
      intro η σ hσ
      change Approx B (denote (Tm.rename ρ (c.plug t)) η) (subst σ (Tm.rename ρ (c.plug u)))
      rw [denote_rename, subst_rename]
      refine ih _ _ ?_
      intro E x
      rw [Env.lookup_ofFun]
      exact hσ (ρ x)

/-- Formal approximation of open terms gives contextual approximation. -/
private theorem ctxApprox_of_oApprox {Γ : List Ty} {A : Ty} {t u : Tm Γ A} (h : OApprox t u) :
    CtxApprox t u := by
  intro C n hn
  have hC := oApprox_plug h C PUnit.unit Sub.id (fun x => nomatch x)
  rw [subst_id] at hC
  exact hC n (by rw [hn.denote_numeral]; exact Part.mem_some n)

/-- **Milner's context lemma for PCF.** For PCF terms $t$ and $u$ of type $A$ in typing context
$\Gamma$, $t$ contextually approximates $u$ if and only if, for every substitution $\sigma$ of
closed terms for the variables of $\Gamma$, the closed term $t\sigma$ applicatively approximates
$u\sigma$: whenever closed terms $P_1, \ldots, P_k$ make $t\sigma\,P_1 \cdots P_k$ a term of the
ground type of natural numbers that evaluates to a numeral $n$, the term
$u\sigma\,P_1 \cdots P_k$ also evaluates to $n$. -/
theorem ctxApprox_iff_ciuApprox {Γ : List Ty} {A : Ty} {t u : Tm Γ A} :
    CtxApprox t u ↔ CIUApprox t u := by
  exact ⟨ciu_of_ctxApprox, fun h => ctxApprox_of_oApprox (oApprox_of_ciu h)⟩

/-- **The context lemma for closed PCF terms.** For closed PCF terms $M$ and $N$ of type $A$,
$M$ contextually approximates $N$ if and only if $M$ applicatively approximates $N$. -/
theorem ctxApprox_iff_appApprox {A : Ty} {M N : Tm [] A} : CtxApprox M N ↔ AppApprox A M N := by
  rw [ctxApprox_iff_ciuApprox]
  constructor
  · intro h
    have h' := h Sub.id
    rwa [subst_id, subst_id] at h'
  · intro h σ
    rwa [subst_closed σ M, subst_closed σ N]

/-- **Contextual equivalence in PCF is CIU approximation in both directions.** PCF terms $t$
and $u$ of type $A$ in typing context $\Gamma$ are contextually equivalent if and only if, for
every substitution $\sigma$ of closed terms for the variables of $\Gamma$, each of the closed
terms $t\sigma$ and $u\sigma$ applicatively approximates the other. One direction alone does
not suffice. -/
theorem ctxEquiv_iff_mutual_ciuApprox {Γ : List Ty} {A : Ty} {t u : Tm Γ A} :
    CtxEquiv t u ↔ CIUApprox t u ∧ CIUApprox u t := by
  rw [ctxEquiv_iff_ctxApprox, ctxApprox_iff_ciuApprox, ctxApprox_iff_ciuApprox]

/-- **Contextual approximation is formal approximation by the denotation.** For closed PCF terms
$M$ and $N$ of type $A$, $M$ contextually approximates $N$ if and only if the denotation of $M$
formally approximates $N$. Only $M$ is interpreted; no comparison of the two denotations is
claimed, so this is not full abstraction. -/
theorem ctxApprox_iff_approx_denote {A : Ty} {M N : Tm [] A} :
    CtxApprox M N ↔ Approx A (denote M PUnit.unit) N := by
  constructor
  · intro h
    have hM := approx_denote M PUnit.unit Sub.id (fun x => nomatch x)
    rw [subst_id] at hM
    exact approx_of_approx_appApprox A hM (ctxApprox_iff_appApprox.mp h)
  · intro h
    refine ctxApprox_of_oApprox fun η σ _ => ?_
    rw [subst_closed σ N]
    exact h

/-- **Extensionality of contextual approximation at the ground type.** For closed PCF terms $M$
and $N$ of the ground type of natural numbers, $M$ contextually approximates $N$ if and only if,
for every natural number $n$, if $M$ evaluates to the numeral $n$ then so does $N$. -/
theorem ctxApprox_nat_iff {M N : Tm [] .nat} :
    CtxApprox M N ↔ ∀ n : ℕ, Eval M (numeral n) → Eval N (numeral n) := by
  exact ctxApprox_iff_appApprox

/-- **Extensionality of contextual approximation at function types.** For closed PCF terms $M$
and $N$ of type $A \to B$, $M$ contextually approximates $N$ if and only if, for every closed
term $P$ of type $A$, the application $M\,P$ contextually approximates $N\,P$. -/
theorem ctxApprox_arr_iff {A B : Ty} {M N : Tm [] (A ⇒ B)} :
    CtxApprox M N ↔ ∀ P : Tm [] A, CtxApprox (.app M P) (.app N P) := by
  rw [ctxApprox_iff_appApprox]
  exact forall_congr' fun P => ctxApprox_iff_appApprox.symm

end Tm

end Cslib.Languages.LambdaCalculus.PCF
