/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Insert
public import MathlibExt.Logic.LKSoundness

/-!
# The Hilbert calculus Cmin

The paraconsistent propositional Hilbert calculus $\mathrm{C_{min}}$ over the propositional
formulas `MathlibExt.Logic.LKSoundness.PForm` (built from atoms $p_n$ for $n \in \mathbb{N}$
with the binary connectives $\to$, $\wedge$, $\vee$ and the unary connective $\neg$).

## Main definitions

* `MathlibExt.Logic.Cmin.IsAxiom`: instances of the eleven axiom schemas `(Min1)`-`(Min11)`.
* `MathlibExt.Logic.Cmin.IsDerivation`: finite-sequence derivations from a premise set using
  the axioms of $\mathrm{C_{min}}$ and modus ponens.
* `MathlibExt.Logic.Cmin.Derives`: the inductive syntactic consequence relation
  $\Gamma \vdash_{\mathrm{C_{min}}} A$.
* `MathlibExt.Logic.Cmin.IsTheorem`: theoremhood $\emptyset \vdash_{\mathrm{C_{min}}} A$.

## Main results

* `MathlibExt.Logic.Cmin.derives_iff_exists_isDerivation`: `Derives Γ a` holds if and only if
  there exists a finite-sequence derivation of `a` from `Γ`.
* `MathlibExt.Logic.Cmin.Derives.mono`, `MathlibExt.Logic.Cmin.Derives.cut`: monotonicity
  (`(Con2)`) and transitivity / contextual cut (`(Con3)`) of $\vdash_{\mathrm{C_{min}}}$.
* `MathlibExt.Logic.Cmin.isTheorem_iff_forall_derives`: derivability from the empty set
  coincides with derivability from every premise set.
* `MathlibExt.Logic.Cmin.Derives.deduction`: the deduction metatheorem and its converse.

## References

* [W. A. Carnielli and J. Marcos, *Limits for paraconsistent calculi*
  (§1, pp. 1-3; §2, p. 3)][carnielli1999limits]
* [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*
  (§2, p. 31; §3.1, pp. 47-48)][carnielli2005taxonomy]
* [W. Carnielli, M. E. Coniglio and J. Marcos, *Logics of formal inconsistency*
  (§3.1, Remark 15, p. 16, Definition 28, pp. 24-25; §3.2, Definitions 36 and 40,
  pp. 30-31)][carnielli2007lfi]
-/

@[expose] public section

namespace MathlibExt.Logic.Cmin

open MathlibExt.Logic.LKSoundness

/-- **Axiom schemas of the Hilbert calculus Cmin.** Over the propositional formulas
`MathlibExt.Logic.LKSoundness.PForm` (built from propositional variables $p_n$, $n \in \mathbb{N}$,
with the binary connectives $\wedge$, $\vee$, $\to$ and the unary connective $\neg$), a formula
satisfies `IsAxiom` if it is an instance, for some formulas $A$, $B$ and $C$, of one of the eleven
schemas:

- `(Min1)` $A \to (B \to A)$;
- `(Min2)` $(A \to B) \to ((A \to (B \to C)) \to (A \to C))$;
- `(Min3)` $A \to (B \to (A \wedge B))$;
- `(Min4)` $(A \wedge B) \to A$;
- `(Min5)` $(A \wedge B) \to B$;
- `(Min6)` $A \to (A \vee B)$;
- `(Min7)` $B \to (A \vee B)$;
- `(Min8)` $(A \to C) \to ((B \to C) \to ((A \vee B) \to C))$;
- `(Min9)` $A \vee (A \to B)$;
- `(Min10)` $A \vee \neg A$;
- `(Min11)` $\neg\neg A \to A$.

Introduced by Carnielli and Marcos (1999, §1, pp. 1-3; §2, p. 3) as da Costa's $C_\omega$
(schemas `(1)`-`(10)`) with Dummett's law `(DL)` $A \vee (A \to B)$ added; their schemas
`(1)`-`(8)`, `(DL)`, `(9)` and `(10)` are `(Min1)`-`(Min11)`. In *A taxonomy of C-systems*
(§2, p. 31), Carnielli and Marcos take a denumerable language; fixing the atoms to $p_n$
($n \in \mathbb{N}$) matches Remark 15 of Carnielli, Coniglio and Marcos (2007, §3.1, p. 16).

Sources:
- [W. A. Carnielli and J. Marcos, *Limits for paraconsistent calculi*
  (§1, pp. 1-3; §2, p. 3)][carnielli1999limits].
- [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*
  (§2, p. 31; §3.1, p. 47)][carnielli2005taxonomy].
- [W. Carnielli, M. E. Coniglio and J. Marcos, *Logics of formal inconsistency*
  (§3.1, Remark 15, p. 16, Definition 28, pp. 24-25; §3.2, Definitions 36 and 40,
  pp. 30-31)][carnielli2007lfi]. -/
inductive IsAxiom : PForm → Prop where
  | min1 (a b : PForm) : IsAxiom (.impl a (.impl b a))
  | min2 (a b c : PForm) :
      IsAxiom (.impl (.impl a b) (.impl (.impl a (.impl b c)) (.impl a c)))
  | min3 (a b : PForm) : IsAxiom (.impl a (.impl b (.conj a b)))
  | min4 (a b : PForm) : IsAxiom (.impl (.conj a b) a)
  | min5 (a b : PForm) : IsAxiom (.impl (.conj a b) b)
  | min6 (a b : PForm) : IsAxiom (.impl a (.disj a b))
  | min7 (a b : PForm) : IsAxiom (.impl b (.disj a b))
  | min8 (a b c : PForm) :
      IsAxiom (.impl (.impl a c) (.impl (.impl b c) (.impl (.disj a b) c)))
  | min9 (a b : PForm) : IsAxiom (.disj a (.impl a b))
  | min10 (a : PForm) : IsAxiom (.disj a (.neg a))
  | min11 (a : PForm) : IsAxiom (.impl (.neg (.neg a)) a)

/-- **Finite-sequence derivations in Cmin.** Let $\Gamma$ be a set of propositional formulas in
`MathlibExt.Logic.LKSoundness.PForm` (possibly empty or infinite), let $s$ be a finite sequence of
formulas, and let $A$ be a formula. Then `IsDerivation Γ s A` holds when $s$ is nonempty with last
formula $A$, and for every index $i$ with $0 \le i < |s|$, the entry $s_i$ either belongs to
$\Gamma$, is an instance of one of the eleven axiom schemas `(Min1)`-`(Min11)` (`IsAxiom`), or
follows by modus ponens from two earlier entries of $s$: there exist indices $j < i$ and $k < i$
(in either order) with $s_k = (s_j \to s_i)$. The empty sequence is not a derivation of any formula.

These sources refer to the usual notion of proof from premises by the axioms and modus ponens
without writing out the finite-sequence formulation; this definition formalizes that standard
notion explicitly.

Sources:
- [W. A. Carnielli and J. Marcos, *Limits for paraconsistent calculi*
  (§1, p. 1; §2, p. 3)][carnielli1999limits].
- [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*
  (§3.1, pp. 47-48)][carnielli2005taxonomy].
- [W. Carnielli, M. E. Coniglio and J. Marcos, *Logics of formal inconsistency*
  (§3.1, Definition 28, pp. 24-25; §3.2, Definitions 36 and 40, pp. 30-31)][carnielli2007lfi]. -/
def IsDerivation (Γ : Set PForm) (s : List PForm) (a : PForm) : Prop :=
  s.getLast? = some a ∧
  ∀ i : Fin s.length,
    s[i] ∈ Γ ∨ IsAxiom s[i] ∨
      ∃ (j k : Fin s.length), j < i ∧ k < i ∧ s[k] = .impl s[j] s[i]

/-- **The Hilbert calculus Cmin.** Over the propositional formulas
`MathlibExt.Logic.LKSoundness.PForm` (built from atoms $p_n$, $n \in \mathbb{N}$, with $\wedge$,
$\vee$, $\to$ and $\neg$), let $\Gamma$ be an arbitrary set of formulas (possibly empty or
infinite). The formulas $D$ derivable from $\Gamma$ in $\mathrm{C_{min}}$, written
$\Gamma \vdash_{\mathrm{C_{min}}} D$ (`Derives Γ D`), form the least set of formulas containing
every member of $\Gamma$ and every instance, for formulas $A$, $B$ and $C$, of the eleven axiom
schemas (`IsAxiom`):

- `(Min1)` $A \to (B \to A)$;
- `(Min2)` $(A \to B) \to ((A \to (B \to C)) \to (A \to C))$;
- `(Min3)` $A \to (B \to (A \wedge B))$;
- `(Min4)` $(A \wedge B) \to A$;
- `(Min5)` $(A \wedge B) \to B$;
- `(Min6)` $A \to (A \vee B)$;
- `(Min7)` $B \to (A \vee B)$;
- `(Min8)` $(A \to C) \to ((B \to C) \to ((A \vee B) \to C))$;
- `(Min9)` $A \vee (A \to B)$;
- `(Min10)` $A \vee \neg A$;
- `(Min11)` $\neg\neg A \to A$,

and closed under modus ponens as its only inference rule: if $\Gamma \vdash_{\mathrm{C_{min}}} A$
and $\Gamma \vdash_{\mathrm{C_{min}}} A \to B$, then $\Gamma \vdash_{\mathrm{C_{min}}} B$.

Introduced by Carnielli and Marcos (1999, §1, pp. 1-3; §2, p. 3) as da Costa's $C_\omega$
(schemas `(1)`-`(10)`) extended by Dummett's law `(DL)` $A \vee (A \to B)$ with modus ponens as
its only rule; their schemas `(1)`-`(8)`, `(DL)`, `(9)` and `(10)` are `(Min1)`-`(Min11)`. The
cited sources present derivability via proofs from premises rather than as a least set;
`derives_iff_exists_isDerivation` shows that this inductive definition agrees with finite-sequence
derivations (`IsDerivation`). In *A taxonomy of C-systems* (§2, p. 31), Carnielli and Marcos take
a denumerable language; fixing the atoms to $p_n$ ($n \in \mathbb{N}$) matches Remark 15 of
Carnielli, Coniglio and Marcos (2007, §3.1, p. 16).

Sources:
- [W. A. Carnielli and J. Marcos, *Limits for paraconsistent calculi*
  (§1, pp. 1-3; §2, p. 3)][carnielli1999limits].
- [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*
  (§2, p. 31; §3.1, pp. 47-48)][carnielli2005taxonomy].
- [W. Carnielli, M. E. Coniglio and J. Marcos, *Logics of formal inconsistency*
  (§3.1, Remark 15, p. 16, Definition 28, pp. 24-25; §3.2, Definitions 36 and 40,
  pp. 30-31)][carnielli2007lfi]. -/
inductive Derives (Γ : Set PForm) : PForm → Prop where
  | hyp {a : PForm} : a ∈ Γ → Derives Γ a
  | ax {a : PForm} : IsAxiom a → Derives Γ a
  | mp {a b : PForm} : Derives Γ a → Derives Γ (.impl a b) → Derives Γ b

/-- **Theorems of Cmin.** A propositional formula $A$ in `MathlibExt.Logic.LKSoundness.PForm` is a
theorem of $\mathrm{C_{min}}$ (`IsTheorem A`) when $\emptyset \vdash_{\mathrm{C_{min}}} A$, that
is, `Derives ∅ A`.

Carnielli and Marcos (1999, §1, p. 3) and Carnielli, Coniglio and Marcos (2007, §3.1, Definition
28, p. 25) define a theorem as a formula derivable from the empty set. In *A taxonomy of C-systems*
(§2, p. 31), Carnielli and Marcos instead define a thesis as a formula inferred from every theory;
`isTheorem_iff_forall_derives` shows that the two notions coincide for $\mathrm{C_{min}}$.

Sources:
- [W. A. Carnielli and J. Marcos, *Limits for paraconsistent calculi*
  (§1, p. 3; §2, p. 3)][carnielli1999limits].
- [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*
  (§2, p. 31; §3.1, pp. 47-48)][carnielli2005taxonomy].
- [W. Carnielli, M. E. Coniglio and J. Marcos, *Logics of formal inconsistency*
  (§3.1, Definition 28, p. 25; §3.2, Definitions 36 and 40, pp. 30-31)][carnielli2007lfi]. -/
def IsTheorem (a : PForm) : Prop := Derives ∅ a

/-- **Equivalence of inductive derivability and finite-sequence derivations in Cmin.** For every
set $\Gamma$ of formulas in `MathlibExt.Logic.LKSoundness.PForm` (empty or nonempty, finite or
infinite) and every formula $A$, $\Gamma \vdash_{\mathrm{C_{min}}} A$ (`Derives Γ A`) holds if and
only if there exists a finite sequence $s$ of formulas satisfying `IsDerivation Γ s A`.

Derived here from the definitions of `Derives` and `IsDerivation`. -/
theorem derives_iff_exists_isDerivation (Γ : Set PForm) (a : PForm) :
    Derives Γ a ↔ ∃ s : List PForm, IsDerivation Γ s a := by
  constructor
  · intro h
    induction h with
    | @hyp x hx =>
      refine ⟨[x], rfl, fun i => Or.inl ?_⟩
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      simpa [hi] using hx
    | @ax x hx =>
      refine ⟨[x], rfl, fun i => Or.inr (Or.inl ?_)⟩
      have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
      simpa [hi] using hx
    | @mp x y _ _ ih₁ ih₂ =>
      obtain ⟨s₁, hlast₁, hstep₁⟩ := ih₁
      obtain ⟨s₂, hlast₂, hstep₂⟩ := ih₂
      have hne₁ : s₁ ≠ [] := fun hnil => by simp [hnil] at hlast₁
      have hne₂ : s₂ ≠ [] := fun hnil => by simp [hnil] at hlast₂
      have hpos₁ : 0 < s₁.length := List.length_pos_iff.mpr hne₁
      have hpos₂ : 0 < s₂.length := List.length_pos_iff.mpr hne₂
      have hval₁ : s₁[s₁.length - 1] = x := by
        rw [List.getLast?_eq_some_getLast hne₁] at hlast₁
        have h := Option.some.inj hlast₁
        rwa [List.getLast_eq_getElem] at h
      have hval₂ : s₂[s₂.length - 1] = .impl x y := by
        rw [List.getLast?_eq_some_getLast hne₂] at hlast₂
        have h := Option.some.inj hlast₂
        rwa [List.getLast_eq_getElem] at h
      let s : List PForm := s₁ ++ (s₂ ++ [y])
      have hlen : s.length = s₁.length + (s₂.length + 1) := by simp [s]
      have hget₁ : ∀ m (hm : m < s₁.length), s[m]'(by omega) = s₁[m] := fun m hm => by
        dsimp only [s]
        exact List.getElem_append_left hm
      have hget₂ : ∀ m (hm : m < s₂.length),
          s[s₁.length + m]'(by omega) = s₂[m] := fun m hm => by
        dsimp only [s]
        rw [List.getElem_append_right (Nat.le_add_right s₁.length m)]
        simp [List.getElem_append_left hm]
      have hget₃ : s[s₁.length + s₂.length]'(by omega) = y := by
        dsimp only [s]
        rw [List.getElem_append_right (Nat.le_add_right s₁.length s₂.length)]
        simp [List.getElem_append_right (Nat.le_refl s₂.length)]
      refine ⟨s, by simp [s], ?_⟩
      intro i
      by_cases h1 : i.val < s₁.length
      · have hgi : s[i] = s₁[i.val] := hget₁ i.val h1
        rcases hstep₁ ⟨i.val, h1⟩ with hmem | hax | ⟨j, k, hj, hk, heq⟩
        · exact Or.inl (hgi ▸ hmem)
        · exact Or.inr (Or.inl (hgi ▸ hax))
        · refine Or.inr (Or.inr ⟨⟨j.val, by omega⟩, ⟨k.val, by omega⟩, hj, hk, ?_⟩)
          change s[k.val]'(by omega) = .impl (s[j.val]'(by omega)) s[i]
          rw [hget₁ k.val k.isLt, hget₁ j.val j.isLt, hgi]
          exact heq
      · by_cases h2 : i.val < s₁.length + s₂.length
        · have hi2 : i.val - s₁.length < s₂.length := by omega
          have hgi : s[i] = s₂[i.val - s₁.length] := by
            have hidx : s₁.length + (i.val - s₁.length) = i.val := by omega
            have h' := hget₂ (i.val - s₁.length) hi2
            simpa [hidx] using h'
          rcases hstep₂ ⟨i.val - s₁.length, hi2⟩ with hmem | hax | ⟨j, k, hj, hk, heq⟩
          · exact Or.inl (hgi ▸ hmem)
          · exact Or.inr (Or.inl (hgi ▸ hax))
          · refine Or.inr (Or.inr
              ⟨⟨s₁.length + j.val, by omega⟩, ⟨s₁.length + k.val, by omega⟩, ?_, ?_, ?_⟩)
            · change s₁.length + j.val < i.val
              have hj' : j.val < i.val - s₁.length := hj
              omega
            · change s₁.length + k.val < i.val
              have hk' : k.val < i.val - s₁.length := hk
              omega
            · change s[s₁.length + k.val]'(by omega) =
                .impl (s[s₁.length + j.val]'(by omega)) s[i]
              rw [hget₂ k.val k.isLt, hget₂ j.val j.isLt, hgi]
              exact heq
        · have hi3 : i.val = s₁.length + s₂.length := by omega
          have hgi : s[i] = y := by
            simpa [hi3] using hget₃
          refine Or.inr (Or.inr
            ⟨⟨s₁.length - 1, by omega⟩, ⟨s₁.length + (s₂.length - 1), by omega⟩,
              by change s₁.length - 1 < i.val; omega,
              by change s₁.length + (s₂.length - 1) < i.val; omega, ?_⟩)
          change s[s₁.length + (s₂.length - 1)]'(by omega) =
            .impl (s[s₁.length - 1]'(by omega)) s[i]
          rw [hget₂ (s₂.length - 1) (by omega), hget₁ (s₁.length - 1) (by omega),
            hgi, hval₁, hval₂]
  · rintro ⟨s, hlast, hstep⟩
    have hall : ∀ n (hn : n < s.length), Derives Γ s[n] := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro hn
        rcases hstep ⟨n, hn⟩ with hmem | hax | ⟨j, k, hj, hk, heq⟩
        · exact .hyp hmem
        · exact .ax hax
        · have hdj : Derives Γ s[j.val] := ih j.val hj j.isLt
          have hdk : Derives Γ s[k.val] := ih k.val hk k.isLt
          have heq' : s[k.val] = .impl s[j.val] s[n] := heq
          rw [heq'] at hdk
          exact .mp hdj hdk
    have hne : s ≠ [] := fun hnil => by simp [hnil] at hlast
    have hpos : 0 < s.length := List.length_pos_iff.mpr hne
    have hval : s[s.length - 1] = a := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      have h := Option.some.inj hlast
      rwa [List.getLast_eq_getElem] at h
    have hder := hall (s.length - 1) (by omega)
    rwa [hval] at hder

/-- **Monotonicity of Cmin (Con2).** For sets $\Gamma \subseteq \Delta$ of propositional
formulas in `MathlibExt.Logic.LKSoundness.PForm` and any formula $A$, if
$\Gamma \vdash_{\mathrm{C_{min}}} A$ then $\Delta \vdash_{\mathrm{C_{min}}} A$.

Derived here from the definition of `Derives`; this is property `(Con2)` required of a consequence
relation by Carnielli and Marcos in *A taxonomy of C-systems*.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*
(§2, (Con2), p. 31)][carnielli2005taxonomy]. -/
theorem Derives.mono {Γ Δ : Set PForm} {a : PForm} (hsub : Γ ⊆ Δ) (h : Derives Γ a) :
    Derives Δ a := by
  induction h with
  | hyp ha => exact .hyp (hsub ha)
  | ax ha => exact .ax ha
  | mp _ _ iha ihab => exact .mp iha ihab

/-- **Transitivity and contextual cut of Cmin (Con3).** For sets $\Gamma, \Delta$ of formulas in
`MathlibExt.Logic.LKSoundness.PForm` and formulas $A, B$, if $\Delta \vdash_{\mathrm{C_{min}}} A$
and $\Gamma \cup \{A\} \vdash_{\mathrm{C_{min}}} B$, then
$\Delta \cup \Gamma \vdash_{\mathrm{C_{min}}} B$.

Derived here from the definition of `Derives`; this is property `(Con3)` required of a consequence
relation by Carnielli and Marcos in *A taxonomy of C-systems*.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*
(§2, (Con3), p. 31)][carnielli2005taxonomy]. -/
theorem Derives.cut {Γ Δ : Set PForm} {a b : PForm}
    (ha : Derives Δ a) (hb : Derives (insert a Γ) b) : Derives (Δ ∪ Γ) b := by
  induction hb with
  | hyp hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hxΓ
    · exact ha.mono Set.subset_union_left
    · exact .hyp (Set.mem_union_right Δ hxΓ)
  | ax hx => exact .ax hx
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- **Theorems coincide with theses in Cmin.** A formula $A$ in
`MathlibExt.Logic.LKSoundness.PForm` satisfies `IsTheorem A`
($\emptyset \vdash_{\mathrm{C_{min}}} A$) if and only if $\Gamma \vdash_{\mathrm{C_{min}}} A$
for every set $\Gamma$ of formulas.

Derived here from monotonicity, connecting the definition of a thesis in *A taxonomy of C-systems*
with the definition of a theorem in Carnielli and Marcos (1999) and Carnielli, Coniglio and Marcos
(2007).

Sources:
- [W. A. Carnielli and J. Marcos, *Limits for paraconsistent calculi*
  (§1, p. 3)][carnielli1999limits].
- [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems* (§2, p. 31)][carnielli2005taxonomy].
- [W. Carnielli, M. E. Coniglio and J. Marcos, *Logics of formal inconsistency*
  (§3.1, Definition 28, p. 25)][carnielli2007lfi]. -/
theorem isTheorem_iff_forall_derives {a : PForm} : IsTheorem a ↔ ∀ Γ, Derives Γ a :=
  ⟨fun h Γ => h.mono (Set.empty_subset Γ), fun h => h ∅⟩

/-- **Self-implication in Cmin.** For every set $\Gamma$ of formulas in
`MathlibExt.Logic.LKSoundness.PForm` and every formula $A$,
$\Gamma \vdash_{\mathrm{C_{min}}} A \to A$.

Derived here from `(Min1)`, `(Min2)` and modus ponens. -/
theorem Derives.imp_self (Γ : Set PForm) (a : PForm) : Derives Γ (.impl a a) :=
  .mp (.ax (.min1 a (.impl a a)))
    (.mp (.ax (.min1 a a)) (.ax (.min2 a (.impl a a) a)))

/-- **Deduction metatheorem for Cmin and its converse.** For every set $\Gamma$ of formulas in
`MathlibExt.Logic.LKSoundness.PForm` (possibly empty or infinite) and all formulas $A$ and $B$,
$\Gamma \cup \{A\} \vdash_{\mathrm{C_{min}}} B$ if and only if
$\Gamma \vdash_{\mathrm{C_{min}}} A \to B$.

Source: [W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*
(§3.1, Theorem 3.1 and its converse, p. 48)][carnielli2005taxonomy]. -/
theorem Derives.deduction {Γ : Set PForm} {a b : PForm} :
    Derives (insert a Γ) b ↔ Derives Γ (.impl a b) := by
  constructor
  · intro h
    induction h with
    | @hyp x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hxΓ
      · exact Derives.imp_self Γ x
      · exact .mp (.hyp hxΓ) (.ax (.min1 x a))
    | @ax x hx =>
      exact .mp (.ax hx) (.ax (.min1 x a))
    | @mp x y _ _ ih₁ ih₂ =>
      exact .mp ih₂ (.mp ih₁ (.ax (.min2 a x y)))
  · intro h
    exact .mp (.hyp (Set.mem_insert a Γ)) (h.mono (Set.subset_insert a Γ))

end MathlibExt.Logic.Cmin
