/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries

/-!
# Unfolding a conjunctive-query view

A view is evaluated on the input database. If the view head has distinct variables and all
calls match its arity, each use in an outer query can be replaced by a copy of its body,
with head variables substituted positionally and local variables renamed separately for
each call.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries

namespace ViewUnfolding

/-- **Atoms of a conjunctive query.** An atom $R(x_1, \dots, x_k)$ is a relation name
$R \in \mathbb N$ together with a finite list $(x_1, \dots, x_k)$ of variables $x_i \in \mathbb N$,
possibly empty and possibly with repetitions.

Source: derived here. -/
abbrev Atom := ℕ × List ℕ

/-- **Renaming the variables of the outer query.** The variable $x \in \mathbb N$ of the outer
query is renamed $2x$.

Source: derived here. -/
def outerVar (x : ℕ) : ℕ := 2 * x

/-- **Renaming the other variables of a copy of the view.** For a bijection
$\pi : \mathbb N \times \mathbb N \to \mathbb N$, a body position $i \in \mathbb N$ and a variable
$x \in \mathbb N$, the renamed variable is $2\pi(i, x) + 1$.

Source: derived here. -/
def localVar (pair : (ℕ × ℕ) ≃ ℕ) (i x : ℕ) : ℕ := 2 * pair (i, x) + 1

/-- **The argument matched to a head variable.** For lists $(v_1, \dots, v_k)$ and
$(u_1, \dots, u_m)$ of variables and a variable $x$, the value is $u_j$ for the least
$j \le \min(k, m)$ with $v_j = x$; there is no value when there is no such $j$.

Source: derived here. -/
def headArg : List ℕ → List ℕ → ℕ → Option ℕ
  | v :: vs, u :: us, x => if x = v then some u else headArg vs us x
  | _, _, _ => none

private theorem headArg_here (v u : ℕ) (vs us : List ℕ) :
    headArg (v :: vs) (u :: us) v = some u := by
  change (if v = v then some u else headArg vs us v) = some u
  rw [ite_eq_left rfl]

private theorem headArg_next {v x : ℕ} (u : ℕ) (vs us : List ℕ) (h : x ≠ v) :
    headArg (v :: vs) (u :: us) x = headArg vs us x := by
  change (if x = v then some u else headArg vs us x) = headArg vs us x
  rw [ite_eq_right h]

private theorem headArg_mem {hs args : List ℕ} {x y : ℕ}
    (h : headArg hs args x = some y) : x ∈ hs := by
  induction hs generalizing args with
  | nil => cases args <;> cases h
  | cons v vs ih =>
      cases args with
      | nil => cases h
      | cons u us =>
          by_cases hx : x = v
          · exact List.mem_cons.mpr (Or.inl hx)
          · have ht := (headArg_next u vs us hx).symm.trans h
            exact List.mem_cons.mpr (Or.inr (ih (args := us) ht))

private theorem agree_of_head_map_eq {σ ρ : Assign} {hs args : List ℕ} {x y : ℕ}
    (hmap : hs.map ρ = args.map σ) (h : headArg hs args x = some y) : ρ x = σ y := by
  induction hs generalizing args with
  | nil => cases args <;> cases h
  | cons v vs ih =>
      cases args with
      | nil => cases hmap
      | cons u us =>
          change ρ v :: vs.map ρ = σ u :: us.map σ at hmap
          obtain ⟨hh, ht⟩ := List.cons.inj hmap
          by_cases hx : x = v
          · subst x
            rw [headArg_here] at h
            exact hh.trans (congrArg σ (Option.some.inj h))
          · exact ih (args := us) ht ((headArg_next u vs us hx).symm.trans h)

private theorem head_map_eq_of_agree {σ ρ : Assign} {hs args : List ℕ}
    (hnd : hs.Nodup) (hlen : hs.length = args.length)
    (ha : ∀ x y, headArg hs args x = some y → ρ x = σ y) :
    hs.map ρ = args.map σ := by
  induction hs generalizing args with
  | nil =>
      cases args with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons v vs ih =>
      cases args with
      | nil => simp at hlen
      | cons u us =>
          obtain ⟨hv, hnd'⟩ := List.nodup_cons.mp hnd
          have hh := ha v u (headArg_here v u vs us)
          have ht : vs.map ρ = us.map σ := by
            refine ih (args := us) hnd' (Nat.succ.inj hlen) ?_
            intro x y h
            have hx : x ≠ v := fun h' => hv (h' ▸ headArg_mem h)
            exact ha x y ((headArg_next u vs us hx).trans h)
          change ρ v :: vs.map ρ = σ u :: us.map σ
          rw [hh, ht]

/-- **Renaming a variable of a copy of the view.** For a bijection
$\pi : \mathbb N \times \mathbb N \to \mathbb N$, a body position $i$, a view head
$(v_1, \dots, v_k)$, an argument list $(u_1, \dots, u_m)$ and a variable $x$: if some
$j \le \min(k, m)$ has $v_j = x$, then $x$ is renamed $2u_j$ for the least such $j$; otherwise it
is renamed $2\pi(i, x) + 1$.

Source: derived here. -/
def viewVar (pair : (ℕ × ℕ) ≃ ℕ) (i : ℕ) (hs args : List ℕ) (x : ℕ) : ℕ :=
  match headArg hs args x with
  | some y => outerVar y
  | none => localVar pair i x

/-- **Renaming the variables of an atom.** For a map $f : \mathbb N \to \mathbb N$, the atom
$R(x_1, \dots, x_k)$ becomes $R(f(x_1), \dots, f(x_k))$.

Source: derived here. -/
def renameAtom (f : ℕ → ℕ) (a : Atom) : Atom := (a.1, a.2.map f)

/-- **Unfolding one atom.** Let $\pi : \mathbb N \times \mathbb N \to \mathbb N$ be a bijection,
$r$ a relation name, $V$ a conjunctive query (the view) with head $(v_1, \dots, v_k)$, $i$ a body
position and $R(u_1, \dots, u_m)$ an atom. If $R \ne r$, the result is the single atom
$R(2u_1, \dots, 2u_m)$. If $R = r$, it is the list of the atoms of the body of $V$, in order, in
each of which every variable $x$ becomes $2u_j$ for the least $j \le \min(k, m)$ with $v_j = x$,
or $2\pi(i, x) + 1$ if there is no such $j$.

Source: derived here. -/
def inlineAtom (pair : (ℕ × ℕ) ≃ ℕ) (r : ℕ) (view : CQ) (i : ℕ) (a : Atom) :
    List Atom :=
  if a.1 = r then view.body.map (renameAtom (viewVar pair i view.head a.2))
  else [renameAtom outerVar a]

/-- **Unfolding a list of atoms.** Let $\pi : \mathbb N \times \mathbb N \to \mathbb N$ be a
bijection, $r$ a relation name, $V$ a conjunctive query (the view) with head $(v_1, \dots, v_k)$,
$i \in \mathbb N$ a start position and $A_0, \dots, A_{\ell - 1}$ atoms. The result lists, for
$t = 0, \dots, \ell - 1$ in order: the atom $R(2u_1, \dots, 2u_m)$ if $A_t = R(u_1, \dots, u_m)$
with $R \ne r$; and if $R = r$, the atoms of the body of $V$, in order, in each of which every
variable $x$ becomes $2u_j$ for the least $j \le \min(k, m)$ with $v_j = x$, or
$2\pi(i + t, x) + 1$ if there is no such $j$. Every atom advances the position, whether or not it
is named $r$.

Source: derived here. -/
def inlineBody (pair : (ℕ × ℕ) ≃ ℕ) (r : ℕ) (view : CQ) :
    ℕ → List Atom → List Atom
  | _, [] => []
  | i, a :: as' => inlineAtom pair r view i a ++ inlineBody pair r view (i + 1) as'

end ViewUnfolding

open ViewUnfolding

/-- **Unfolding a view in a conjunctive query.** Let
$\pi : \mathbb N \times \mathbb N \to \mathbb N$ be a bijection, $r$ a relation name, $V$ a
conjunctive query (the view) with head $(v_1, \dots, v_k)$ and $Q$ a conjunctive query with head
$(y_1, \dots, y_n)$ and body $A_0, \dots, A_{\ell - 1}$, both with variables in $\mathbb N$ and no
constants. The unfolding of $V$ in $Q$ is the conjunctive query with head $(2y_1, \dots, 2y_n)$
whose body lists, for $t = 0, \dots, \ell - 1$ in order: the atom $R(2u_1, \dots, 2u_m)$ if
$A_t = R(u_1, \dots, u_m)$ with $R \ne r$; and if $R = r$, the atoms of the body of $V$, in
order, in each of which every variable $x$ becomes $2u_j$ for the least $j \le \min(k, m)$ with
$v_j = x$, or $2\pi(t, x) + 1$ if there is no such $j$. The copied atoms are not unfolded again,
even those named $r$.

Source: derived here. Replacing the head variables of the view by the arguments of the atom,
position by position, and renaming the other variables of each copy apart follow [S. Abiteboul,
R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (§4.3, Example 4.3.1,
p. 49)][abiteboul1995foundations]; the encoding of variables by even and odd numbers is this
formalization's. -/
def inlineView (pair : (ℕ × ℕ) ≃ ℕ) (r : ℕ) (view outer : CQ) : CQ :=
  ⟨outer.head.map outerVar, inlineBody pair r view 0 outer.body⟩

/-- **Satisfying a conjunctive query through a view.** Let $D$ be a database (a finite set
$D(R)$ of tuples of natural numbers for each relation name $R \in \mathbb N$), $r$ a relation
name, $V$ a conjunctive query (the view) with head $(v_1, \dots, v_k)$, $Q$ a conjunctive query and
$\sigma : \mathbb N \to \mathbb N$ an assignment. Then $\sigma$ satisfies $Q$ on $D$ through $V$
when every atom $R(u_1, \dots, u_m)$ of the body of $Q$ meets this condition: if $R \ne r$,
$(\sigma(u_1), \dots, \sigma(u_m)) \in D(R)$; if $R = r$, some assignment $\rho$ has
$(\rho(x_1), \dots, \rho(x_p)) \in D(S)$ for every atom $S(x_1, \dots, x_p)$ of the body of $V$
and $(\rho(v_1), \dots, \rho(v_k)) = (\sigma(u_1), \dots, \sigma(u_m))$, which forces $m = k$.
The body of $V$ is read in $D$ for every relation name, $r$ included.

Source: derived here, after the value that a conjunctive query program gives to a relation it
defines, in [S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995
(§4.3, p. 49)][abiteboul1995foundations]. Reading $r$ in $D$ inside $V$, when $r$ is also a relation
name of $D$, is this formalization's convention. -/
def SatisfiesWithView (D : DB) (r : ℕ) (view outer : CQ) (σ : Assign) : Prop :=
  ∀ a ∈ outer.body,
    if a.1 = r then ∃ ρ : Assign, Satisfies D view ρ ∧ view.head.map ρ = a.2.map σ
    else a.2.map σ ∈ D a.1

private def AtomHoldsWith (D : DB) (r : ℕ) (view : CQ) (σ : Assign) (a : Atom)
    (ρ : Assign) : Prop :=
  if a.1 = r then Satisfies D view ρ ∧ view.head.map ρ = a.2.map σ
  else a.2.map σ ∈ D a.1

private theorem staged_atom_iff (D : DB) (r : ℕ) (view : CQ) (σ : Assign) (a : Atom) :
    (if a.1 = r then ∃ ρ : Assign, Satisfies D view ρ ∧ view.head.map ρ = a.2.map σ
      else a.2.map σ ∈ D a.1) ↔ ∃ ρ, AtomHoldsWith D r view σ a ρ := by
  unfold AtomHoldsWith
  by_cases h : a.1 = r
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
    exact ⟨fun ha => ⟨fun _ => 0, ha⟩, fun ⟨_, ha⟩ => ha⟩

private def WitnessesFor (D : DB) (r : ℕ) (view : CQ) (σ : Assign) :
    (ℕ → Assign) → List Atom → Prop
  | _, [] => True
  | w, a :: as' => AtomHoldsWith D r view σ a (w 0) ∧
      WitnessesFor D r view σ (fun j => w (j + 1)) as'

private theorem exists_witnesses {D : DB} {r : ℕ} {view : CQ} {σ : Assign} (body : List Atom)
    (h : ∀ a ∈ body, ∃ ρ, AtomHoldsWith D r view σ a ρ) :
    ∃ w, WitnessesFor D r view σ w body := by
  induction body with
  | nil => exact ⟨fun _ _ => 0, trivial⟩
  | cons a body ih =>
      obtain ⟨ρ, hρ⟩ := h a (List.mem_cons.mpr (Or.inl rfl))
      obtain ⟨w, hw⟩ := ih (fun b hb => h b (List.mem_cons.mpr (Or.inr hb)))
      let more : ℕ → Assign := fun
        | 0 => ρ
        | j + 1 => w j
      refine ⟨more, ?_⟩
      change AtomHoldsWith D r view σ a ρ ∧ WitnessesFor D r view σ w body
      exact ⟨hρ, hw⟩

private def extendedAssign (pair : (ℕ × ℕ) ≃ ℕ) (σ : Assign) (w : ℕ → Assign) : Assign :=
  fun n => if n % 2 = 0 then σ (n / 2) else w (pair.symm (n / 2)).1 (pair.symm (n / 2)).2

private theorem extendedAssign_outer (pair : (ℕ × ℕ) ≃ ℕ) (σ : Assign) (w : ℕ → Assign)
    (x : ℕ) : extendedAssign pair σ w (outerVar x) = σ x := by
  have hmod : outerVar x % 2 = 0 := by unfold outerVar; omega
  have hdiv : outerVar x / 2 = x := by unfold outerVar; omega
  unfold extendedAssign
  rw [ite_eq_left hmod, hdiv]

private theorem extendedAssign_local (pair : (ℕ × ℕ) ≃ ℕ) (σ : Assign) (w : ℕ → Assign)
    (i x : ℕ) : extendedAssign pair σ w (localVar pair i x) = w i x := by
  have hmod : localVar pair i x % 2 ≠ 0 := by unfold localVar; omega
  have hdiv : localVar pair i x / 2 = pair (i, x) := by unfold localVar; omega
  unfold extendedAssign
  rw [ite_eq_right hmod, hdiv, pair.symm_apply_apply]

private theorem renamed_atom_iff (D : DB) (τ : Assign) (f : ℕ → ℕ) (a : Atom) :
    (renameAtom f a).2.map τ ∈ D (renameAtom f a).1 ↔ a.2.map (τ ∘ f) ∈ D a.1 := by
  change (a.2.map f).map τ ∈ D a.1 ↔ _
  rw [List.map_map]

private theorem inline_atom_forward {D : DB} {pair : (ℕ × ℕ) ≃ ℕ} {r i : ℕ}
    {view : CQ} {σ τ ρ : Assign} (heven : ∀ x, τ (outerVar x) = σ x)
    (hodd : ∀ x, τ (localVar pair i x) = ρ x) {a : Atom}
    (ha : AtomHoldsWith D r view σ a ρ) :
    ∀ b ∈ inlineAtom pair r view i a, b.2.map τ ∈ D b.1 := by
  intro b hb
  unfold inlineAtom at hb
  unfold AtomHoldsWith at ha
  by_cases hr : a.1 = r
  · rw [ite_eq_left hr] at ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    have hf : τ ∘ viewVar pair i view.head a.2 = ρ := by
      funext x
      change τ (viewVar pair i view.head a.2 x) = ρ x
      unfold viewVar
      cases hx : headArg view.head a.2 x with
      | none => exact hodd x
      | some y => exact (heven y).trans (agree_of_head_map_eq ha.2 hx).symm
    apply (renamed_atom_iff D τ _ c).mpr
    rw [hf]
    exact ha.1 c hc
  · rw [ite_eq_right hr] at ha hb
    obtain rfl := List.mem_singleton.mp hb
    have hf : τ ∘ outerVar = σ := funext heven
    apply (renamed_atom_iff D τ _ a).mpr
    rwa [hf]

private theorem inline_body_forward {D : DB} {pair : (ℕ × ℕ) ≃ ℕ} {r : ℕ}
    {view : CQ} {σ τ : Assign} (heven : ∀ x, τ (outerVar x) = σ x)
    (body : List Atom) (i : ℕ) (w : ℕ → Assign)
    (hodd : ∀ j x, τ (localVar pair (i + j) x) = w j x)
    (h : WitnessesFor D r view σ w body) :
    ∀ b ∈ inlineBody pair r view i body, b.2.map τ ∈ D b.1 := by
  induction body generalizing i w with
  | nil => intro b hb; cases hb
  | cons a body ih =>
      change AtomHoldsWith D r view σ a (w 0) ∧
        WitnessesFor D r view σ (fun j => w (j + 1)) body at h
      intro b hb
      change b ∈ inlineAtom pair r view i a ++ inlineBody pair r view (i + 1) body at hb
      rcases List.mem_append.mp hb with hfirst | hrest
      · have hhere (x : ℕ) : τ (localVar pair i x) = w 0 x := by
          exact hodd 0 x
        exact inline_atom_forward heven hhere h.1 b hfirst
      · have htail (j x : ℕ) : τ (localVar pair (i + 1 + j) x) = w (j + 1) x := by
          have hi : i + 1 + j = i + (j + 1) := by omega
          rw [hi]
          exact hodd (j + 1) x
        exact ih (i + 1) (fun j => w (j + 1)) htail h.2 b hrest

private theorem inline_atom_reverse {D : DB} {pair : (ℕ × ℕ) ≃ ℕ} {r i : ℕ}
    {view : CQ} {σ τ : Assign} (heven : ∀ x, τ (outerVar x) = σ x)
    (hnd : view.head.Nodup) {a : Atom} (ha : a.1 = r → a.2.length = view.head.length)
    (h : ∀ b ∈ inlineAtom pair r view i a, b.2.map τ ∈ D b.1) :
    ∃ ρ, AtomHoldsWith D r view σ a ρ := by
  by_cases hr : a.1 = r
  · let f := viewVar pair i view.head a.2
    let ρ : Assign := τ ∘ f
    refine ⟨ρ, ?_⟩
    unfold AtomHoldsWith
    rw [ite_eq_left hr]
    constructor
    · intro b hb
      have hmem : renameAtom f b ∈ inlineAtom pair r view i a := by
        unfold inlineAtom
        rw [ite_eq_left hr]
        exact List.mem_map.mpr ⟨b, hb, rfl⟩
      exact (renamed_atom_iff D τ f b).mp (h _ hmem)
    · apply head_map_eq_of_agree hnd (ha hr).symm
      intro x y hxy
      change τ (viewVar pair i view.head a.2 x) = σ y
      unfold viewVar
      rw [hxy]
      exact heven y
  · refine ⟨fun _ => 0, ?_⟩
    unfold AtomHoldsWith
    rw [ite_eq_right hr]
    have hmem : renameAtom outerVar a ∈ inlineAtom pair r view i a := by
      unfold inlineAtom
      rw [ite_eq_right hr]
      exact List.mem_cons.mpr (Or.inl rfl)
    have hfact := (renamed_atom_iff D τ outerVar a).mp (h _ hmem)
    have hf : τ ∘ outerVar = σ := funext heven
    rwa [hf] at hfact

private theorem inline_body_reverse {D : DB} {pair : (ℕ × ℕ) ≃ ℕ} {r : ℕ}
    {view : CQ} {σ τ : Assign} (heven : ∀ x, τ (outerVar x) = σ x)
    (hnd : view.head.Nodup) (body : List Atom) (i : ℕ)
    (hArity : ∀ a ∈ body, a.1 = r → a.2.length = view.head.length)
    (h : ∀ b ∈ inlineBody pair r view i body, b.2.map τ ∈ D b.1) :
    ∀ a ∈ body, ∃ ρ, AtomHoldsWith D r view σ a ρ := by
  induction body generalizing i with
  | nil => intro a ha; cases ha
  | cons a body ih =>
      change ∀ b ∈ inlineAtom pair r view i a ++ inlineBody pair r view (i + 1) body,
        b.2.map τ ∈ D b.1 at h
      intro b hb
      rcases List.mem_cons.mp hb with hEq | hb
      · subst b
        exact inline_atom_reverse (a := a) heven hnd
          (hArity _ (List.mem_cons.mpr (Or.inl rfl)))
          (fun c hc => h c (List.mem_append.mpr (Or.inl hc)))
      · exact ih (i + 1) (fun c hc => hArity c (List.mem_cons.mpr (Or.inr hc)))
          (fun c hc => h c (List.mem_append.mpr (Or.inr hc))) b hb

/-- **Unfolding a view preserves satisfaction.** Let
$\pi : \mathbb N \times \mathbb N \to \mathbb N$ be a bijection, $D$ a database (a finite set
$D(R)$ of tuples of natural numbers for each relation name $R \in \mathbb N$), $r$ a relation
name, $V$ and $Q$ conjunctive queries without constants (the view and the outer query) and
$\sigma : \mathbb N \to \mathbb N$ an assignment. Assume that the head $(v_1, \dots, v_k)$ of $V$
has no repeated variable and that every atom of the body of $Q$ named $r$ has exactly $k$
arguments. Then the following are equivalent:

1. every atom $R(u_1, \dots, u_m)$ of the body of $Q$ with $R \ne r$ has
   $(\sigma(u_1), \dots, \sigma(u_m)) \in D(R)$, and every atom $r(u_1, \dots, u_k)$ of it has
   $(\sigma(u_1), \dots, \sigma(u_k)) = (\rho(v_1), \dots, \rho(v_k))$ for some assignment $\rho$
   with $(\rho(x_1), \dots, \rho(x_p)) \in D(S)$ for every atom $S(x_1, \dots, x_p)$ of the body
   of $V$ (read in $D$, even for $S = r$);
2. some assignment $\tau$ has $\tau(2x) = \sigma(x)$ for every $x \in \mathbb N$ and
   $(\tau(x_1), \dots, \tau(x_p)) \in D(S)$ for every atom $S(x_1, \dots, x_p)$ of the body of
   the unfolding of $V$ in $Q$: the body of $Q$, in order, with each atom $R(u_1, \dots, u_m)$,
   $R \ne r$, renamed $R(2u_1, \dots, 2u_m)$, and each atom $r(u_1, \dots, u_k)$ at position $t$
   (counted from $0$ over all atoms of the body) replaced by a copy of the body of $V$ in which
   each $v_j$ becomes $2u_j$ and every other variable $x$ becomes $2\pi(t, x) + 1$.

Source: derived here. The unfolding follows [S. Abiteboul, R. Hull and V. Vianu, *Foundations of
Databases*, Addison-Wesley, 1995 (§4.3, Example 4.3.1, p. 49)][abiteboul1995foundations]; reading
$r$ in $D$ inside $V$ is this formalization's convention. -/
theorem satisfiesWithView_iff_exists_satisfies_inlineView (pair : (ℕ × ℕ) ≃ ℕ)
    (D : DB) (r : ℕ) (view outer : CQ) (σ : Assign) (hnd : view.head.Nodup)
    (hArity : ∀ a ∈ outer.body, a.1 = r → a.2.length = view.head.length) :
    SatisfiesWithView D r view outer σ ↔
      ∃ τ : Assign, Satisfies D (inlineView pair r view outer) τ ∧ ∀ x, τ (2 * x) = σ x := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_witnesses outer.body (fun a ha =>
      (staged_atom_iff D r view σ a).mp (h a ha))
    let τ := extendedAssign pair σ w
    have heven (x : ℕ) : τ (outerVar x) = σ x := extendedAssign_outer pair σ w x
    have hodd (j x : ℕ) : τ (localVar pair (0 + j) x) = w j x := by
      rw [Nat.zero_add]
      exact extendedAssign_local pair σ w j x
    refine ⟨τ, ?_, heven⟩
    exact inline_body_forward heven outer.body 0 w hodd hw
  · rintro ⟨τ, hτ, heven⟩ a ha
    have hb : ∀ b ∈ inlineBody pair r view 0 outer.body, b.2.map τ ∈ D b.1 := hτ
    exact (staged_atom_iff D r view σ a).mpr
      (inline_body_reverse heven hnd outer.body 0 hArity hb a ha)

end Cslib.Databases.ConjunctiveQueries
