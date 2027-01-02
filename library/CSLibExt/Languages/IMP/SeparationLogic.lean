/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Separation logic for heap IMP
-/
module

public import CSLibExt.Languages.IMP.HeapStep
public import CSLibExt.Languages.IMP.Hoare
public import CSLibExt.Languages.IMP.Equivalence

/-!
# Separation logic

Heap assertions are predicates on a store and a heap. The separating
conjunction `P ⋆ Q` splits the heap into two disjoint parts satisfying `P`
and `Q` respectively. `SepValid P c Q` is fault-avoiding validity: from
any store and heap satisfying `P`, the command `c` is safe (no reachable
configuration is stuck), and every terminating execution ends in a store
and heap satisfying `Q`.

The file proves the algebra of separating conjunction, the structural
rules, the local heap rules, the frame rule, and a bridge embedding
ordinary Hoare validity for heap-free commands.
-/

@[expose] public section

namespace Cslib.IMP

/-- **Heap assertion.** A heap assertion is a predicate on a store and a heap: it assigns a
proposition to every store $s$ and every heap $h$. Heap assertions serve as the preconditions
and postconditions of separation logic. -/
abbrev HAssertion := State → Heap → Prop

namespace HAssertion

/-- **Entailment of heap assertions.** A heap assertion $P$ entails a heap assertion $Q$ when, for
every store $s$ and every heap $h$, if $P$ holds of $s$ and $h$, then $Q$ holds of $s$ and $h$. -/
def Entails (P Q : HAssertion) : Prop :=
  ∀ ⦃s h⦄, P s h → Q s h

theorem entails_refl (P : HAssertion) : P.Entails P :=
  fun {_s _h} h => h

theorem Entails.trans {P Q R : HAssertion}
    (h1 : P.Entails Q) (h2 : Q.Entails R) : P.Entails R :=
  fun {_s _h} h => h2 (h1 h)

/-- **Empty-heap assertion.** The heap assertion $\mathrm{emp}$ holds of a store $s$ and a heap
$h$ exactly when $h$ is the empty heap, whatever the store $s$ is. -/
def emp : HAssertion := fun _ h => h = ∅

/-- **Pure assertion.** For a proposition $p$, the pure assertion of $p$ holds of a store $s$ and
a heap $h$ exactly when $h$ is the empty heap and $p$ is true. -/
def pure (p : Prop) : HAssertion := fun _ h => h = ∅ ∧ p

/-- **Points-to assertion.** For natural numbers $a$ and $v$, the assertion $a \mapsto v$ holds of
a store $s$ and a heap $h$ exactly when $h$ is the singleton heap that maps the address $a$ to the
value $v$ and allocates no other address. -/
def pointsTo (a v : Nat) : HAssertion :=
  fun _ h => h = Finmap.singleton a v

/-- **Separating conjunction.** For heap assertions $P$ and $Q$, the assertion $P \star Q$ holds
of a store $s$ and a heap $h$ when there are disjoint heaps $h_1$ and $h_2$ with
$h = h_1 \cup h_2$ such that $P(s, h_1)$ and $Q(s, h_2)$. -/
def star (P Q : HAssertion) : HAssertion :=
  fun s h => ∃ h₁ h₂, Heap.Disjoint h₁ h₂ ∧ h = h₁ ∪ h₂ ∧ P s h₁ ∧ Q s h₂

scoped infixr:60 " ⋆ " => star

/-- **Existential heap assertion.** For a function $p$ assigning a heap assertion $p(n)$ to each
natural number $n$ (an address or a value), the assertion $\exists n,\ p(n)$ holds of a store $s$
and a heap $h$ exactly when $p(n)$ holds of $s$ and $h$ for some natural number $n$. -/
def hexists (p : Nat → HAssertion) : HAssertion :=
  fun s h => ∃ a, p a s h

/-- **Conjunction of heap assertions.** For heap assertions $P$ and $Q$, the assertion
$P \wedge Q$ holds of a store $s$ and a heap $h$ exactly when $P$ holds of $s$ and $h$ and $Q$
holds of $s$ and the same heap $h$. -/
def hand (P Q : HAssertion) : HAssertion :=
  fun s h => P s h ∧ Q s h

theorem star_def {P Q : HAssertion} {s : State} {h : Heap} :
    (P ⋆ Q) s h ↔
      ∃ h₁ h₂, Heap.Disjoint h₁ h₂ ∧ h = h₁ ∪ h₂ ∧ P s h₁ ∧ Q s h₂ :=
  Iff.rfl

theorem star_comm {P Q : HAssertion} : (P ⋆ Q).Entails (Q ⋆ P) := by
  rintro s _ ⟨h₁, h₂, hd, rfl, hP, hQ⟩
  exact ⟨h₂, h₁, hd.symm, Finmap.union_comm_of_disjoint hd, hQ, hP⟩

theorem star_assoc {P Q R : HAssertion} :
    ((P ⋆ Q) ⋆ R) = (P ⋆ (Q ⋆ R)) := by
  funext s h
  refine propext ⟨?_, ?_⟩
  · rintro ⟨_, h₃, hd, rfl, ⟨h₁, h₂, hd₁₂, rfl, hP, hQ⟩, hR⟩
    obtain ⟨hd₁₃, hd₂₃⟩ := (Finmap.disjoint_union_left _ _ _).1 hd
    exact ⟨h₁, h₂ ∪ h₃, (Finmap.disjoint_union_right _ _ _).2 ⟨hd₁₂, hd₁₃⟩, Finmap.union_assoc,
      hP, h₂, h₃, hd₂₃, rfl, hQ, hR⟩
  · rintro ⟨h₁, _, hd, rfl, hP, h₂, h₃, hd₂₃, rfl, hQ, hR⟩
    obtain ⟨hd₁₂, hd₁₃⟩ := (Finmap.disjoint_union_right _ _ _).1 hd
    exact ⟨h₁ ∪ h₂, h₃, (Finmap.disjoint_union_left _ _ _).2 ⟨hd₁₃, hd₂₃⟩, Finmap.union_assoc.symm,
      ⟨h₁, h₂, hd₁₂, rfl, hP, hQ⟩, hR⟩

theorem emp_star {P : HAssertion} : (emp ⋆ P) = P := by
  funext s h
  refine propext ⟨?_, fun hP =>
    ⟨∅, h, Heap.disjoint_empty_left h, Finmap.empty_union.symm, rfl, hP⟩⟩
  rintro ⟨_, h₂, -, rfl, rfl, hP⟩
  rwa [Finmap.empty_union]

theorem star_emp {P : HAssertion} : (P ⋆ emp) = P := by
  funext s h
  refine propext ⟨?_, fun hP =>
    ⟨h, ∅, Heap.disjoint_empty_right h, Finmap.union_empty.symm, hP, rfl⟩⟩
  rintro ⟨h₁, _, -, rfl, hP, rfl⟩
  rwa [Finmap.union_empty]

theorem star_mono {P₁ P₂ Q₁ Q₂ : HAssertion}
    (hP : P₁.Entails P₂) (hQ : Q₁.Entails Q₂) :
    (P₁ ⋆ Q₁).Entails (P₂ ⋆ Q₂) :=
  fun _ _ ⟨h₁, h₂, hd, heq, h1, h2⟩ => ⟨h₁, h₂, hd, heq, hP h1, hQ h2⟩

theorem pointsTo_disjoint_false {a v w : Nat} :
    (pointsTo a v ⋆ pointsTo a w).Entails (fun _ _ => False) := by
  rintro s _ ⟨_, _, hd, -, rfl, rfl⟩
  exact hd a (by simp) (by simp)

end HAssertion

open scoped HAssertion

/-- **Separation-logic triple validity.** For heap assertions $P$, $Q$ and a heap command $c$,
the triple $\lbrace P \rbrace\ c\ \lbrace Q \rbrace$ is valid (in the fault-avoiding sense)
when, for every store $s$ and heap $h$ with $P(s, h)$, the configuration $(c, s, h)$ is safe
(no configuration reachable from it is stuck at a command other than $\mathtt{skip}$), and
whenever $(c, s, h)$ reaches $(\mathtt{skip}, s', h')$ in finitely many heap steps,
$Q(s', h')$ holds. -/
def SepValid (P : HAssertion) (c : HeapCmd) (Q : HAssertion) : Prop :=
  ∀ ⦃s h⦄, P s h → Safe (c, s, h) ∧
    ∀ ⦃s' h'⦄, HSteps (c, s, h) (.skip, s', h') → Q s' h'

/-- An invariant proves a triple. Let $\Phi$ be a predicate on heap configurations. If every
configuration $(c, s, h)$ with $P(s, h)$ satisfies $\Phi$, every heap step from a configuration
satisfying $\Phi$ leads to one satisfying $\Phi$, and every configuration satisfying $\Phi$
either is $(\mathtt{skip}, s, h)$ for some $s$ and $h$ with $Q(s, h)$ or can take a heap step,
then the triple $\lbrace P \rbrace\ c\ \lbrace Q \rbrace$ is valid. -/
private theorem sepValid_of_invariant {P Q : HAssertion} {c : HeapCmd} (Φ : HConfig → Prop)
    (h0 : ∀ ⦃s h⦄, P s h → Φ (c, s, h)) (hstep : ∀ ⦃cfg cfg'⦄, Φ cfg → HStep cfg cfg' → Φ cfg')
    (hend : ∀ ⦃cfg⦄, Φ cfg → (∃ s h, cfg = (.skip, s, h) ∧ Q s h) ∨ ∃ cfg', HStep cfg cfg') :
    SepValid P c Q := by
  intro s h hP
  have hΦ : ∀ cfg, HSteps (c, s, h) cfg → Φ cfg := fun cfg hs => by
    induction hs with
    | refl => exact h0 hP
    | tail _ h ih => exact hstep ih h
  refine ⟨fun cfg hs => (hend (hΦ cfg hs)).imp_left ?_, fun s' h' hs => ?_⟩
  · rintro ⟨s, h, rfl, -⟩
    rfl
  · obtain ⟨_, _, ⟨⟩, hQ⟩ | ⟨_, h⟩ := hend (hΦ _ hs)
    exacts [hQ, absurd h HStep.skip_not_step]

/-- A configuration is safe for $Q$ when it is safe and $Q(s, h)$ holds whenever it reaches
$(\mathtt{skip}, s, h)$ in finitely many heap steps. -/
private def SafeFor (Q : HAssertion) (cfg : HConfig) : Prop :=
  Safe cfg ∧ ∀ ⦃s h⦄, HSteps cfg (.skip, s, h) → Q s h

/-- If a configuration is safe for $Q$, then so is every configuration it steps to. -/
private theorem SafeFor.step {Q : HAssertion} {cfg cfg' : HConfig} (hc : SafeFor Q cfg)
    (h : HStep cfg cfg') : SafeFor Q cfg' :=
  ⟨hc.1.of_steps (.single h), fun _ _ hs => hc.2 (.head h hs)⟩

/-- A configuration that is safe for $Q$ either is $(\mathtt{skip}, s, h)$ for some $s$ and $h$
with $Q(s, h)$ or can take a heap step. -/
private theorem SafeFor.skip_or_step {Q : HAssertion} {cfg : HConfig} (hc : SafeFor Q cfg) :
    (∃ s h, cfg = (.skip, s, h) ∧ Q s h) ∨ ∃ cfg', HStep cfg cfg' := by
  obtain ⟨c, s, h⟩ := cfg
  refine (hc.1 _ .refl).imp_left fun hskip => ?_
  obtain rfl : c = .skip := hskip
  exact ⟨s, h, rfl, hc.2 .refl⟩

/-- If $(c_1, s, h)$ is safe for $R$, then $(c_1; c_2, s, h)$ can take a heap step, and every heap
step from it leads either to $(c_2, s, h)$, with $R(s, h)$, or to $(c_1'; c_2, s', h')$ for some
$(c_1', s', h')$ that is safe for $R$. -/
private theorem SafeFor.seq_step {R : HAssertion} {c₁ c₂ : HeapCmd} {s : State} {h : Heap}
    (hc : SafeFor R (c₁, s, h)) : (∃ cfg', HStep (.seq c₁ c₂, s, h) cfg') ∧
      ∀ cfg', HStep (.seq c₁ c₂, s, h) cfg' → (cfg' = (c₂, s, h) ∧ R s h) ∨
        ∃ c₁' s' h', cfg' = (.seq c₁' c₂, s', h') ∧ SafeFor R (c₁', s', h') := by
  refine ⟨?_, fun cfg' hst => ?_⟩
  · obtain ⟨_, _, ⟨⟩, -⟩ | ⟨⟨_, _, _⟩, hst⟩ := hc.skip_or_step
    exacts [⟨_, .seqSkip _ _ _⟩, ⟨_, .seqStep hst⟩]
  · obtain ⟨rfl, rfl⟩ | ⟨c₁', s', h', hst', rfl⟩ := HStep.seq_iff.1 hst
    exacts [.inl ⟨rfl, hc.2 .refl⟩, .inr ⟨_, _, _, rfl, hc.step hst'⟩]

namespace SepValid

theorem skip (P : HAssertion) : SepValid P .skip P :=
  sepValid_of_invariant (fun cfg => ∃ s h, cfg = (.skip, s, h) ∧ P s h)
    (fun s h hP => ⟨s, h, rfl, hP⟩)
    (fun _ _ ⟨_, _, h, _⟩ hst => absurd (h ▸ hst) HStep.skip_not_step) fun _ => .inl

/-- Validity of a triple for an atomic command. If $(c, s, h)$ can take a step whenever $P(s, h)$
holds, and every step from $(c, s, h)$ with $P(s, h)$ lands at some $(\mathtt{skip}, s', h')$ with
$Q(s', h')$, then the triple $\lbrace P \rbrace\ c\ \lbrace Q \rbrace$ is valid. -/
private theorem of_atomic {P Q : HAssertion} {c : HeapCmd}
    (hex : ∀ ⦃s h⦄, P s h → ∃ cfg', HStep (c, s, h) cfg')
    (hpost : ∀ ⦃s h cfg'⦄, P s h → HStep (c, s, h) cfg' →
      ∃ s' h', cfg' = (.skip, s', h') ∧ Q s' h') : SepValid P c Q := by
  refine sepValid_of_invariant
    (fun cfg => (∃ s h, cfg = (c, s, h) ∧ P s h) ∨ ∃ s h, cfg = (.skip, s, h) ∧ Q s h)
    (fun s h hP => .inl ⟨s, h, rfl, hP⟩) ?_ ?_
  · rintro _ cfg' (⟨s, h, rfl, hP⟩ | ⟨s, h, rfl, -⟩) hst
    exacts [.inr (hpost hP hst), absurd hst HStep.skip_not_step]
  · rintro _ (⟨s, h, rfl, hP⟩ | hQ)
    exacts [.inr (hex hP), .inl hQ]

theorem assign {Q : HAssertion} (name : Nat) (value : AExp) :
    SepValid (fun s h => Q (Function.update s name (value.eval s)) h)
      (.assign name value) Q :=
  of_atomic (fun s h _ => ⟨_, .assign s name value h⟩)
    fun _ _ _ hQ hst => ⟨_, _, HStep.assign_iff.1 hst, hQ⟩

theorem seq {P R Q : HAssertion} {c₁ c₂ : HeapCmd}
    (h₁ : SepValid P c₁ R) (h₂ : SepValid R c₂ Q) :
    SepValid P (.seq c₁ c₂) Q := by
  refine sepValid_of_invariant
    (fun cfg => (∃ c s h, cfg = (.seq c c₂, s, h) ∧ SafeFor R (c, s, h)) ∨ SafeFor Q cfg)
    (fun s h hP => .inl ⟨_, _, _, rfl, h₁ hP⟩) ?_ ?_
  · rintro _ cfg' (⟨c, s, h, rfl, hc⟩ | hc) hst
    · obtain ⟨rfl, hR⟩ | h := hc.seq_step.2 _ hst
      exacts [.inr (h₂ hR), .inl h]
    · exact .inr (hc.step hst)
  · rintro _ (⟨c, s, h, rfl, hc⟩ | hc)
    exacts [.inr hc.seq_step.1, hc.skip_or_step]

theorem consequence {P P' Q Q' : HAssertion} {c : HeapCmd}
    (hpre : P.Entails P') (hvalid : SepValid P' c Q')
    (hpost : Q'.Entails Q) : SepValid P c Q :=
  fun _ _ hP => (hvalid (hpre hP)).imp_right fun h _ _ hs => hpost (h hs)

theorem ite {P Q : HAssertion} {guard : BExp} {t e : HeapCmd}
    (hthen : SepValid (fun s h => P s h ∧ guard.eval s = true) t Q)
    (helse : SepValid (fun s h => P s h ∧ guard.eval s = false) e Q) :
    SepValid P (.ite guard t e) Q := by
  refine sepValid_of_invariant (fun cfg => (∃ s h, cfg = (.ite guard t e, s, h) ∧ P s h) ∨
    SafeFor Q cfg) (fun s h hP => .inl ⟨_, _, rfl, hP⟩) ?_ ?_
  · rintro _ cfg' (⟨s, h, rfl, hP⟩ | hc) hst
    · obtain ⟨hg, rfl⟩ | ⟨hg, rfl⟩ := HStep.ite_iff.1 hst
      exacts [.inr (hthen ⟨hP, hg⟩), .inr (helse ⟨hP, hg⟩)]
    · exact .inr (hc.step hst)
  · rintro _ (⟨s, h, rfl, -⟩ | hc)
    · cases hg : guard.eval s
      exacts [.inr ⟨_, .iteFalse hg⟩, .inr ⟨_, .iteTrue hg⟩]
    · exact hc.skip_or_step

/-- **Separation-logic while rule.** Let $I$ be a heap assertion, $b$ a Boolean expression and
$c$ a heap command. Write $I \wedge b$ for the assertion that holds of a store $s$ and a heap
$h$ when $I(s, h)$ holds and $b$ evaluates to true in $s$, and $I \wedge \neg b$ for the one
that holds when $I(s, h)$ holds and $b$ evaluates to false in $s$. If the triple
$\lbrace I \wedge b \rbrace\ c\ \lbrace I \rbrace$ is valid, then so is the triple
$\lbrace I \rbrace\ \mathtt{while}\ b\ \mathtt{do}\ c\ \lbrace I \wedge \neg b \rbrace$. -/
theorem whileLoop {I : HAssertion} {guard : BExp} {body : HeapCmd}
    (hbody : SepValid (fun s h => I s h ∧ guard.eval s = true) body I) :
    SepValid I (.while guard body)
      (fun s h => I s h ∧ guard.eval s = false) := by
  -- invariant: at the loop head or the unfolded conditional with `I`, inside a body that is
  -- safe for `I`, or at `skip` with `I` and a false guard
  refine sepValid_of_invariant (fun cfg =>
    (∃ s h, (cfg = (.while guard body, s, h) ∨
      cfg = (.ite guard (.seq body (.while guard body)) .skip, s, h)) ∧ I s h) ∨
    (∃ c s h, cfg = (.seq c (.while guard body), s, h) ∧ SafeFor I (c, s, h)) ∨
    ∃ s h, cfg = (.skip, s, h) ∧ I s h ∧ guard.eval s = false)
    (fun s h hI => .inl ⟨s, h, .inl rfl, hI⟩) ?_ ?_
  · rintro _ cfg' (⟨s, h, rfl | rfl, hI⟩ | ⟨c, s, h, rfl, hc⟩ | ⟨s, h, rfl, -⟩) hst
    · exact .inl ⟨s, h, .inr (HStep.while_iff.1 hst), hI⟩
    · obtain ⟨hg, rfl⟩ | ⟨hg, rfl⟩ := HStep.ite_iff.1 hst
      exacts [.inr (.inl ⟨_, _, _, rfl, hbody ⟨hI, hg⟩⟩), .inr (.inr ⟨_, _, rfl, hI, hg⟩)]
    · obtain ⟨rfl, hI⟩ | h := hc.seq_step.2 _ hst
      exacts [.inl ⟨s, h, .inl rfl, hI⟩, .inr (.inl h)]
    · exact absurd hst HStep.skip_not_step
  · rintro _ (⟨s, h, rfl | rfl, hI⟩ | ⟨c, s, h, rfl, hc⟩ | hQ)
    · exact .inr ⟨_, .whileStep guard body s h⟩
    · cases hg : guard.eval s
      exacts [.inr ⟨_, .iteFalse hg⟩, .inr ⟨_, .iteTrue hg⟩]
    · exact .inr hc.seq_step.1
    · exact .inl hQ

theorem read {Q : HAssertion} (name : Nat) (addr : AExp) :
    SepValid (fun s h => ∃ v, h = Finmap.singleton (addr.eval s) v ∧
        Q (Function.update s name v) h)
      (.read name addr) Q := by
  refine of_atomic ?_ ?_
  · rintro s _ ⟨v, rfl, -⟩
    exact ⟨_, .read Finmap.lookup_singleton_eq⟩
  · rintro s _ cfg' ⟨v, rfl, hQ⟩ hst
    obtain ⟨v', hv, rfl⟩ := HStep.read_iff.1 hst
    rw [Finmap.lookup_singleton_eq, Option.some.injEq] at hv
    exact ⟨_, _, rfl, hv ▸ hQ⟩

theorem write {Q : HAssertion} (addr value : AExp) :
    SepValid (fun s h => ∃ v, h = Finmap.singleton (addr.eval s) v ∧
        Q s (Finmap.singleton (addr.eval s) (value.eval s)))
      (.write addr value) Q := by
  refine of_atomic ?_ ?_
  · rintro s _ ⟨v, rfl, -⟩
    exact ⟨_, .write (by simp)⟩
  · rintro s _ cfg' ⟨v, rfl, hQ⟩ hst
    exact ⟨_, _, (HStep.write_iff.1 hst).2, by rwa [Finmap.insert_singleton_eq]⟩

theorem alloc {Q : HAssertion} (name : Nat) (value : AExp) :
    SepValid (fun s h => h = ∅ ∧ ∀ a,
        Q (Function.update s name a)
          (Finmap.singleton a (value.eval s)))
      (.alloc name value) Q := by
  refine of_atomic (fun s h _ => ⟨_, .alloc (Heap.exists_notMem h).choose_spec⟩) ?_
  · rintro s _ cfg' ⟨rfl, hQ⟩ hst
    obtain ⟨a, -, rfl⟩ := HStep.alloc_iff.1 hst
    exact ⟨_, _, rfl, hQ a⟩

theorem free {Q : HAssertion} (addr : AExp) :
    SepValid (fun s h => ∃ v, h = Finmap.singleton (addr.eval s) v ∧
        Q s ∅)
      (.free addr) Q := by
  refine of_atomic ?_ ?_
  · rintro s _ ⟨v, rfl, -⟩
    exact ⟨_, .free (by simp)⟩
  · rintro s _ cfg' ⟨v, rfl, hQ⟩ hst
    refine ⟨_, _, (HStep.free_iff.1 hst).2, ?_⟩
    convert hQ
    refine Finmap.ext_lookup fun x => ?_
    obtain rfl | hx := eq_or_ne x (addr.eval s)
    · rw [Finmap.lookup_erase, Finmap.lookup_empty]
    · rw [Finmap.lookup_erase_ne hx, Finmap.lookup_eq_none.2 (by simpa using hx),
        Finmap.lookup_empty]

/-- **Frame rule.** Let $P$, $Q$ and $R$ be heap assertions and $c$ a heap command. Suppose the
separation-logic triple with precondition $P$, command $c$ and postcondition $Q$ is valid, and
suppose that whenever $R$ holds of a store $s$ and a heap $h$, it also holds of $s'$ and $h$ for
every store $s'$ that agrees with $s$ on every variable outside the set of variables that $c$ may
assign to. Then the triple with precondition $P \star R$, command $c$ and postcondition
$Q \star R$ is valid, where $\star$ denotes separating conjunction. -/
theorem frame {P Q R : HAssertion} {c : HeapCmd}
    (hvalid : SepValid P c Q)
    (hR : ∀ ⦃s h s'⦄, R s h →
      (∀ x, x ∉ c.modVars → s' x = s x) → R s' h) :
    SepValid (P ⋆ R) c (Q ⋆ R) := by
  rintro s _ ⟨h₁, hf, hd, rfl, hP, hRf⟩
  obtain ⟨hsafe, hterm⟩ := hvalid hP
  refine ⟨?_, fun s' h' hsteps => ?_⟩
  · rintro ⟨c', s', h'⟩ hsteps
    obtain ⟨h₂, -, -, rfl, hsafe'⟩ := HSteps.decompose_of_safe hd hsafe hsteps
    exact (hsafe' _ .refl).imp_right HStep.exists_step_frame
  · obtain ⟨h₂, hs, hd₂, rfl, -⟩ := HSteps.decompose_of_safe hd hsafe hsteps
    exact ⟨h₂, hf, hd₂, rfl, hterm hs, hR hRf (HSteps.store_agree hs)⟩

/-- **Hoare validity embeds into separation validity.** Let $P$ and $Q$ be store assertions and
$c$ a command of plain IMP. If the partial-correctness Hoare triple with precondition $P$, command
$c$ and postcondition $Q$ is valid, then the separation-logic triple for the embedding of $c$ into
heap IMP is valid with the precondition that holds of a store $s$ and any heap exactly when $P(s)$
holds and the postcondition that holds of a store $s$ and any heap exactly when $Q(s)$ holds.

Embedded commands are always safe, never change the heap, and terminate exactly when the plain
command does. -/
theorem of_valid {P Q : Assertion} {c : Cmd} (hvalid : Valid P c Q) :
    SepValid (fun s _ => P s) c.toHeap (fun s _ => Q s) := by
  refine fun s h hP => ⟨safe_toHeap c s h, fun s' h' hs => ?_⟩
  obtain ⟨c₂, hc, hs, -⟩ := HSteps.of_toHeap hs
  obtain rfl := Cmd.toHeap_eq_skip.1 hc.symm
  exact Valid.iff_terminates.1 hvalid hP hs

/-- **Framed embedding of Hoare validity.** Let $P$ and $Q$ be store assertions, $R$ a heap
assertion and $c$ a command of plain IMP, and write $\hat c$ for the embedding of $c$ into heap
IMP. Suppose the partial-correctness Hoare triple with precondition $P$, command $c$ and
postcondition $Q$ is valid, and suppose that whenever $R$ holds of a store $s$ and a heap $h$, it
also holds of $s'$ and $h$ for every store $s'$ that agrees with $s$ on every variable outside the
set of variables that $\hat c$ may assign to. Write $\tilde P$ and $\tilde Q$ for the heap
assertions that hold of a store $s$ and any heap exactly when $P(s)$, respectively $Q(s)$, holds.
Then the separation-logic triple with precondition $\tilde P \star R$, command $\hat c$ and
postcondition $\tilde Q \star R$ is valid, where $\star$ denotes separating conjunction. -/
theorem of_valid_frame {P Q : Assertion} {R : HAssertion} {c : Cmd}
    (h : Valid P c Q)
    (hR : ∀ ⦃s h s'⦄, R s h →
      (∀ x, x ∉ c.toHeap.modVars → s' x = s x) → R s' h) :
    SepValid ((fun s _ => P s) ⋆ R) c.toHeap ((fun s _ => Q s) ⋆ R) :=
  frame (of_valid h) hR

end SepValid

end Cslib.IMP
