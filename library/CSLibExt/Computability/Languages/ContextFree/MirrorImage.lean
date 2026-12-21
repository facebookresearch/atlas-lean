/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.InverseHom
public import CSLibExt.Computability.Languages.ContextFree.NonClosure
public import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic

/-! # Mirrored images of regular and context-free root languages -/

@[expose] public section

namespace Cslib.Language

variable {α : Type*} {Q : Type}

/-- **Mirrored image of a language.** For a language $L$ over an alphabet $\Sigma$, form
$uu^R$ for each root $u\in L$, with $u^R$ denoting reversal. No finiteness is required here.

Source: Root-language formulation of Boaz Barak,
[*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf),
6 December 2023, Exercises 6.1(7), p. 249, and 10.1(7), p. 373 (not read; unverified).
Both predicates test the root. -/
def mirrorImage (L : Language α) : Language α := {w | ∃ u ∈ L, w = u ++ u.reverse}

/-- **Testing a known mirror word.** Over any alphabet, $uu^R$ belongs to the mirrored image
of a language $L$ exactly when the root $u$ belongs to $L$; $u^R$ denotes reversal.

Source: Root test for Boaz Barak,
[*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf),
6 December 2023, Exercises 6.1(7), p. 249, and 10.1(7), p. 373 (not read; unverified). -/
theorem mem_mirrorImage_self_iff (L : Language α) (u : List α) :
    u ++ u.reverse ∈ mirrorImage L ↔ u ∈ L := by
  constructor
  · rintro ⟨v, hv, he⟩
    have hlen := congrArg List.length he
    simp only [List.length_append, List.length_reverse] at hlen
    exact List.append_inj_left he (by omega) ▸ hv
  · exact fun hu => ⟨u, hu, rfl⟩

/-- **Mirror grammar of a finite automaton.** Given a deterministic finite automaton $M$ with
finite state type $Q$ and finite input alphabet $\Sigma$, use $Q$ as nonterminals and start
at the initial state. For each state $q$ and letter $a$ use $q\to a\,\delta(q,a)\,a$;
add $q\to\varepsilon$ precisely at accepting states. Here $\delta$ is the transition of $M$.

Source: Construction chosen here for Boaz Barak,
[*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf),
6 December 2023, Exercise 10.1(7), p. 373, restricted to regular root predicates
(not read; unverified). -/
noncomputable abbrev mirrorGrammar [Fintype α] [Fintype Q] (M : DFA α Q) :
    ContextFreeGrammar α := by
  classical
  exact {
    NT := Q
    initial := M.start
    rules := (Finset.univ.image fun p : Q × α =>
      ⟨p.1, [.terminal p.2, .nonterminal (M.step p.1 p.2), .terminal p.2]⟩) ∪
      ((Finset.univ.filter (· ∈ M.accept)).image fun q => ⟨q, []⟩) }

private theorem mirror_sound [Fintype α] [Fintype Q] (M : DFA α Q) :
    IsValuation (mirrorGrammar M) (fun q => mirrorImage (M.acceptsFrom q)) := by
  classical
  intro r hr
  rcases Finset.mem_union.mp hr with hr | hr
  · obtain ⟨⟨q, a⟩, -, rfl⟩ := Finset.mem_image.mp hr
    intro w hw
    change w ∈ ({[a]} : Language α) * (mirrorImage (M.acceptsFrom (M.step q a)) * ({[a]} * 1)) at hw
    rw [mul_one] at hw
    obtain ⟨_, rfl, _, ht, rfl⟩ := Language.mem_mul.mp hw
    obtain ⟨_, ⟨u, hu, rfl⟩, _, rfl, rfl⟩ := Language.mem_mul.mp ht
    exact ⟨a :: u, hu, by simp [List.append_assoc]⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    rintro w (rfl : w = [])
    exact ⟨[], (Finset.mem_filter.mp hq).2, rfl⟩

private theorem mirror_complete [Fintype α] [Fintype Q] (M : DFA α Q) (u : List α)
    (q : Q) (h : u ∈ M.acceptsFrom q) :
    Yields (mirrorGrammar M) [.nonterminal q] (u ++ u.reverse) := by
  classical
  induction u generalizing q with
  | nil =>
    have hr : ⟨q, []⟩ ∈ (mirrorGrammar M).rules := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
    exact yields_of_rule hr .nil
  | cons a u ih =>
    have hr : ⟨q, [.terminal a, .nonterminal (M.step q a), .terminal a]⟩ ∈
        (mirrorGrammar M).rules :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(q, a), Finset.mem_univ _, rfl⟩)
    have hs := yields_of_rule hr (.terminal a ((ih (M.step q a) h).append (.terminal a .nil)))
    simpa [List.append_assoc] using hs

/-- **Language of the automaton's mirror grammar.** For a deterministic finite automaton $M$
on a finite alphabet with finitely many states, its mirror grammar generates exactly $uu^R$
for roots $u$ accepted by $M$, where $u^R$ is $u$ written backwards.

Source: Grammar chosen here for Boaz Barak,
[*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf),
6 December 2023, Exercise 10.1(7), p. 373, for regular root predicates (not read; unverified). -/
theorem mirrorGrammar_language [Fintype α] [Fintype Q] (M : DFA α Q) :
    (mirrorGrammar M).language = mirrorImage M.accepts := by
  refine le_antisymm (language_le_of_valuation (mirror_sound M)) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact mem_language_iff_yields.mpr (mirror_complete M u M.start hu)

/-- **Regular roots have context-free mirrored images.** For a finite alphabet and a regular
language $L$, the words $uu^R$ with $u\in L$ form a context-free language; $R$ denotes reversal.

Source: Regular-root conclusion for Boaz Barak,
[*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf),
6 December 2023, Exercises 6.1(7), p. 249, and 10.1(7), p. 373 (not read; unverified). -/
theorem mirrorImage_isContextFree_of_isRegular [Finite α] {L : Language α} (h : L.IsRegular) :
    (mirrorImage L).IsContextFree := by
  let _ := Fintype.ofFinite α
  obtain ⟨Q, inst, M, rfl⟩ := h
  exact ⟨mirrorGrammar M, mirrorGrammar_language M⟩

private abbrev sandwich (i j k : ℕ) :=
  List.replicate i false ++ (List.replicate j true ++ List.replicate k false)

private theorem leading (i j k : ℕ) : (sandwich i (j + 1) k).takeWhile (!·) =
    List.replicate i false := by
  simp [sandwich, List.replicate_succ]

private theorem rev_sandwich (i j k : ℕ) : (sandwich i j k).reverse = sandwich k j i := by
  simp [sandwich, List.append_assoc]

/-- **Even binary palindromes need not be regular.** Mirroring the universal binary root
language produces all words $uu^R$ over $\{0,1\}$, a nonregular language.

Source: Counterexample for Boaz Barak,
[*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf),
6 December 2023, Exercise 6.1(7), p. 249, taking both predicates to accept every root
(not read; unverified). -/
theorem mirrorImage_univ_not_isRegular : ¬ (mirrorImage (⊤ : Language Bool)).IsRegular := by
  let L := mirrorImage (⊤ : Language Bool)
  let pre (n : ℕ) := List.replicate n false ++ [true]
  have word (m n) : pre m ++ (pre n).reverse = sandwich m 2 n := by
    simp [pre, sandwich, List.append_assoc]
  have inj : Function.Injective (L.leftQuotient ∘ pre) := by
    intro m n h
    have hm : (pre m).reverse ∈ L.leftQuotient (pre m) := ⟨pre m, trivial, rfl⟩
    change L.leftQuotient (pre m) = L.leftQuotient (pre n) at h
    rw [h] at hm
    obtain ⟨u, -, hu⟩ := hm
    rw [word] at hu
    have he : sandwich m 2 n = sandwich n 2 m := by
      rw [← rev_sandwich, hu, List.reverse_append, List.reverse_reverse]
    have hl := congrArg (fun w : List Bool => (w.takeWhile (!·)).length) he
    simpa only [leading m 1 n, leading n 1 m, List.length_replicate] using hl
  intro h
  exact h.finite_range_leftQuotient.not_infinite
    ((Set.infinite_range_of_injective inj).mono (Set.range_comp_subset_range ..))

/-- **Mirroring equal binary blocks doubles the middle block.** For roots $0^n1^n$, the
mirrored image consists precisely of $0^n1^{2n}0^n$, including the empty word for $n=0$.

Source: Witness language chosen here for Boaz Barak,
[*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf),
6 December 2023, Exercise 10.1(7), p. 373, with context-free root predicates (not read; unverified).
-/
theorem mirrorImage_eqPowLang_binary : mirrorImage (eqPowLang false true) =
    {w | ∃ n, w = List.replicate n false ++ List.replicate (2 * n) true ++
      List.replicate n false} := by
  ext w
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by simp only [List.reverse_append, List.reverse_replicate, List.append_assoc,
      two_mul, List.replicate_add]⟩
  · rintro ⟨n, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    simp only [List.reverse_append, List.reverse_replicate, List.append_assoc, two_mul,
      List.replicate_add]

private def letterCode (s : Fin 3) : List Bool :=
  if s = 1 then [true, true] else [false]

private abbrev ordered (i j k : ℕ) :=
  List.replicate i (0 : Fin 3) ++ List.replicate j 1 ++ List.replicate k 2

private theorem twice (n : ℕ) :
    (List.replicate n [true, true]).flatten = List.replicate (2 * n) true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm _ 2,
      List.replicate_add 2]; rfl

private theorem code_ordered (i j k : ℕ) : ((ordered i j k).map letterCode).flatten =
    sandwich i (2 * j) k := by
  simp only [ordered, List.map_append, List.map_replicate, List.flatten_append]
  change (List.replicate i [false]).flatten ++ (List.replicate j [true, true]).flatten ++
    (List.replicate k [false]).flatten = _
  rw [twice, List.flatten_replicate_singleton, List.flatten_replicate_singleton, List.append_assoc]

private def runs : Language (Fin 3) := {w | ∃ i j k, w = ordered i j k}

private theorem runs_regular : runs.IsRegular := by
  let U (a : Fin 3) := KStar.kstar ({[a]} : Language (Fin 3))
  have hr (a) : (U a).IsRegular := IsRegular.kstar (IsRegular.singleton_word _)
  have he : runs = U 0 * U 1 * U 2 := by
    ext w
    constructor
    · rintro ⟨i, j, k, rfl⟩
      exact Language.mem_mul.mpr ⟨_, Language.mem_mul.mpr ⟨_, mem_kstar_singleton.mpr ⟨i, rfl⟩,
        _, mem_kstar_singleton.mpr ⟨j, rfl⟩, rfl⟩, _, mem_kstar_singleton.mpr ⟨k, rfl⟩, rfl⟩
    · rintro hw
      obtain ⟨u, hu, _, hv, rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨_, hi, _, hj, rfl⟩ := Language.mem_mul.mp hu
      obtain ⟨i, rfl⟩ := mem_kstar_singleton.mp hi
      obtain ⟨j, rfl⟩ := mem_kstar_singleton.mp hj
      obtain ⟨k, rfl⟩ := mem_kstar_singleton.mp hv
      exact ⟨i, j, k, rfl⟩
  rw [he]
  exact IsRegular.mul (IsRegular.mul (hr 0) (hr 1)) (hr 2)

private theorem equal_parameters {i j k n} (he : sandwich i (2 * j) k = sandwich n (2 * n) n) :
    i = n ∧ j = n ∧ k = n := by
  have hj : 2 * j = 2 * n := by
    simpa [sandwich, List.count_append, List.count_replicate] using congrArg (List.count true) he
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_replicate] at hl
  by_cases hz : 2 * j = 0
  · omega
  obtain ⟨m, hm⟩ : ∃ m, 2 * j = m + 1 := ⟨2 * j - 1, by omega⟩
  rw [← hj, hm] at he
  have hp := congrArg (fun w : List Bool => (w.takeWhile (!·)).length) he
  simp only [leading, List.length_replicate] at hp
  omega

/-- **A context-free root whose mirrored image is not context-free.** Take the binary root
language $L=\{0^n1^n:n\ge0\}$. Although $L$ is context-free, the language of $uu^R$ for
$u\in L$ is not context-free. Here the second half reverses the first.

Source: Counterexample for context-free roots in Boaz Barak,
[*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf),
6 December 2023, Exercise 10.1(7), p. 373 (not read; unverified);
it does not give a counterexample with regular roots. -/
theorem mirrorImage_eqPowLang_not_isContextFree : (eqPowLang false true).IsContextFree ∧
    ¬ (mirrorImage (eqPowLang false true)).IsContextFree := by
  refine ⟨eqPowLang_isContextFree .., fun h => anbncnLang_not_isContextFree ?_⟩
  let P : Language (Fin 3) := {w | (w.map letterCode).flatten ∈ mirrorImage (eqPowLang false true)}
  have hP : P.IsContextFree := IsContextFree.preimage_hom h letterCode
  have he : P ⊓ runs = anbncnLang := by
    ext w
    constructor
    · rintro ⟨hm, ⟨i, j, k, rfl⟩⟩
      change ((ordered i j k).map letterCode).flatten ∈ mirrorImage _ at hm
      rw [code_ordered, mirrorImage_eqPowLang_binary] at hm
      obtain ⟨n, hn⟩ := hm
      obtain ⟨rfl, rfl, rfl⟩ := equal_parameters (i := i) (j := j) (k := k) (n := n)
        (by simpa only [sandwich, List.append_assoc] using hn)
      exact ⟨_, rfl⟩
    · rintro ⟨n, rfl⟩
      refine ⟨?_, n, n, n, rfl⟩
      change ((ordered n n n).map letterCode).flatten ∈ mirrorImage _
      rw [code_ordered, mirrorImage_eqPowLang_binary]
      exact ⟨n, (List.append_assoc ..).symm⟩
  rw [← he]
  exact IsContextFree.inf_isRegular hP runs_regular

/-- **Two tests on the root of a binary mirror.** Given binary languages $F,G$, let $H$
contain $uu^R$ exactly for roots $u\in F\cap G$, where $u^R$ is the reversal of $u$.
Regular $F,G$ always give context-free $H$, but can give nonregular $H$. Context-free $F,G$
can give $H$ outside the context-free class.

Source: Boaz Barak,
[*Introduction to Theoretical Computer Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf),
6 December 2023, Exercise 6.1(7), p. 249, and Exercise 10.1(7), p. 373 (not read; unverified).
The latter names
context-free inputs but asks for regular inputs in its counterexample clause; only the former
hypothesis permits the non-context-free output. -/
theorem mirrorImage_two_root_tests :
    (∀ F G : Language Bool, F.IsRegular → G.IsRegular → (mirrorImage (F ⊓ G)).IsContextFree) ∧
    (∃ F G : Language Bool, F.IsRegular ∧ G.IsRegular ∧ ¬ (mirrorImage (F ⊓ G)).IsRegular) ∧
    ∃ F G : Language Bool, F.IsContextFree ∧ G.IsContextFree ∧
      ¬ (mirrorImage (F ⊓ G)).IsContextFree := by
  obtain ⟨hL, hM⟩ := mirrorImage_eqPowLang_not_isContextFree
  exact ⟨fun _ _ hF hG => mirrorImage_isContextFree_of_isRegular (hF.inf hG),
    ⟨⊤, ⊤, IsRegular.top, IsRegular.top, by simpa using mirrorImage_univ_not_isRegular⟩,
    ⟨_, _, hL, hL, by simpa using hM⟩⟩

end Cslib.Language
