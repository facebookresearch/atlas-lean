/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.Named

/-!
# Isomorphic graphs satisfy the same sentences

`relabel G σ` renames the vertices of a graph along a permutation `σ`, keeping a canonical
edge table of length `n * n`; it is isomorphic to `G`. Sentences (named formulas without free
variables) have the same truth value in isomorphic graphs once the extra relations are carried
along the bijection. A strict total order on `Fin n` is the pullback of the standard order along
some permutation, which is how an existentially quantified order is put into standard form.

## Main declarations

* `relabel`, `relabelEquiv`, `relabel_length`, `faginEdge_relabel`, `faginIso_relabel`.
* `faginIso_symm`.
* `eval_faginBase_iso`: truth of a sentence with edge relation and extra relations, transported
  along an isomorphism.
* `exists_perm_of_strictTotal`.
* `atLeast`, `isoType`: sentences for "at least `m` vertices" and "isomorphic to `G`".
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

/-- **Relabelling a graph along a permutation.** For a graph $G$ with $n$ vertices and a
permutation $\sigma$ of its vertices, the graph with $n$ vertices whose row-major edge table, of
length $n^2$, has an edge from $\sigma(a)$ to $\sigma(b)$ exactly when $G$ has an edge from $a$ to
$b$. -/
def relabel (G : FaginGraph) (σ : Equiv.Perm (Fin G.1)) : FaginGraph :=
  (G.1, List.ofFn fun k : Fin (G.1 * G.1) =>
    G.2.getD ((σ.symm (finProdFinEquiv.symm k).1).val * G.1 +
      (σ.symm (finProdFinEquiv.symm k).2).val) false)

theorem relabel_fst (G : FaginGraph) (σ : Equiv.Perm (Fin G.1)) : (relabel G σ).1 = G.1 :=
  rfl

theorem relabel_length (G : FaginGraph) (σ : Equiv.Perm (Fin G.1)) :
    (relabel G σ).2.length = (relabel G σ).1 * (relabel G σ).1 := by
  simp [relabel]

/-- **Vertex bijection of a relabelling.** For a graph $G$ and a permutation $\sigma$ of its
vertices, the bijection $\sigma$ from the vertices of $G$ to the vertices of the relabelled graph,
which has the same number of vertices. -/
def relabelEquiv (G : FaginGraph) (σ : Equiv.Perm (Fin G.1)) : Fin G.1 ≃ Fin (relabel G σ).1 :=
  σ.trans (finCongr (relabel_fst G σ).symm)

@[simp] theorem relabelEquiv_val (G : FaginGraph) (σ : Equiv.Perm (Fin G.1)) (a : Fin G.1) :
    (relabelEquiv G σ a).val = (σ a).val := rfl

theorem faginEdge_relabel (G : FaginGraph) (σ : Equiv.Perm (Fin G.1)) (a b : Fin G.1) :
    faginEdge G a b ↔ faginEdge (relabel G σ) (relabelEquiv G σ a) (relabelEquiv G σ b) := by
  have hk : (σ a).val * G.1 + (σ b).val = (finProdFinEquiv (σ a, σ b)).val := by
    simp only [finProdFinEquiv_apply_val]
    ring
  have hlen : (finProdFinEquiv (σ a, σ b)).val < (relabel G σ).2.length := by
    simpa [relabel] using (finProdFinEquiv (σ a, σ b)).isLt
  change _ ↔ (relabel G σ).2.getD ((σ a).val * G.1 + (σ b).val) false = true
  rw [hk, List.getD_eq_getElem _ _ hlen]
  simp only [relabel, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
  rfl

theorem faginIso_relabel (G : FaginGraph) (σ : Equiv.Perm (Fin G.1)) :
    faginIso G (relabel G σ) :=
  ⟨(relabel_fst G σ).symm, relabelEquiv G σ, faginEdge_relabel G σ⟩

theorem faginIso_symm {G₁ G₂ : FaginGraph} (h : faginIso G₁ G₂) : faginIso G₂ G₁ := by
  obtain ⟨hn, σ, hσ⟩ := h
  refine ⟨hn.symm, σ.symm, fun a b => ?_⟩
  rw [hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **Sentences are invariant under isomorphism.** Let $e$ be an isomorphism from $G_1$ to
$G_2$ (a bijection of vertices preserving and reflecting edges). A named formula without free
variables holds in $G_1$ with extra relations $E$ (every variable denoting $v_1$) iff it holds in
$G_2$ with the extra relations $E$ carried along $e$ (every variable denoting $v_2$). -/
theorem eval_faginBase_iso {G₁ G₂ : FaginGraph} (e : Fin G₁.1 ≃ Fin G₂.1)
    (he : ∀ a b, faginEdge G₁ a b ↔ faginEdge G₂ (e a) (e b))
    (extra : ℕ → List (Fin G₁.1) → Prop) (φ : NFO) (hφ : φ.free = ∅)
    (v₁ : Fin G₁.1) (v₂ : Fin G₂.1) :
    NFO.Eval (faginBase G₁ extra) φ (fun _ => v₁) ↔
      NFO.Eval (faginBase G₂ (fun j l => extra j (l.map e.symm))) φ (fun _ => v₂) := by
  have hS : (fun i l => faginBase G₁ extra i (l.map e.symm)) =
      faginBase G₂ (fun j l => extra j (l.map e.symm)) := by
    funext i l
    by_cases hi : i = 0
    · subst hi
      match l with
      | [] => rfl
      | [_] => rfl
      | [a, b] =>
        simp only [faginBase, List.map_cons, List.map_nil]
        exact propext ((he _ _).trans (by simp))
      | _ :: _ :: _ :: _ => rfl
    · simp [faginBase, hi]
  rw [NFO.eval_equiv e φ, hS]
  exact NFO.eval_congr φ fun x hx => by simp [hφ] at hx

/-- **Strict total orders are relabelled standard orders.** Every strict total order $r$ on
$\{0, \dots, n-1\}$ is the pullback of the standard order along some permutation $e$:
$r(a, b) \iff e(a) < e(b)$. -/
theorem exists_perm_of_strictTotal {n : ℕ} (r : Fin n → Fin n → Prop)
    (irrefl : ∀ a, ¬ r a a) (trans : ∀ a b c, r a b → r b c → r a c)
    (total : ∀ a b, a ≠ b → r a b ∨ r b a) :
    ∃ e : Equiv.Perm (Fin n), ∀ a b, r a b ↔ e a < e b := by
  classical
  -- The position of `a` is the number of elements below it.
  let f : Fin n → ℕ := fun a => (Finset.univ.filter fun b => r b a).card
  have hlt : ∀ a b, r a b → f a < f b := by
    intro a b hab
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset fun c hc => ?_).2 ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact trans _ _ _ hc hab
    · simpa using hab
    · simpa using irrefl a
  have hbound : ∀ a, f a < n := by
    intro a
    calc f a ≤ (Finset.univ.erase a).card := by
          refine Finset.card_le_card fun c hc => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact Finset.mem_erase.2 ⟨fun h => irrefl a (h ▸ hc), Finset.mem_univ _⟩
      _ < n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have := a.isLt
          omega
  let g : Fin n → Fin n := fun a => ⟨f a, hbound a⟩
  have hiff : ∀ a b, r a b ↔ g a < g b := by
    intro a b
    refine ⟨fun h => hlt a b h, fun h => ?_⟩
    by_cases hab : a = b
    · subst hab
      exact absurd h (lt_irrefl _)
    · rcases total a b hab with h' | h'
      · exact h'
      · exact absurd (hlt b a h') (not_lt.2 (le_of_lt h))
  have hinj : Function.Injective g := by
    intro a b h
    by_contra hab
    rcases total a b hab with h' | h'
    · exact ne_of_lt ((hiff a b).1 h') h
    · exact ne_of_gt ((hiff b a).1 h') h
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), fun a b => hiff a b⟩

/-- **Pairwise distinctness of the first $m$ names.** The list of the formulas $\lnot (x_j = x_i)$
for $j < i < m$. -/
def distinctPairs (m : ℕ) : List NFO :=
  (List.range m).flatMap fun i => (List.range i).map fun j => NFO.not (NFO.eq j i)

theorem eval_conj_distinctPairs {α : Type*} (S : ℕ → List α → Prop) (m : ℕ) (ρ : ℕ → α) :
    NFO.Eval S (NFO.conj (distinctPairs m)) ρ ↔ ∀ i < m, ∀ j < i, ρ j ≠ ρ i := by
  simp only [NFO.eval_conj, distinctPairs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro h i hi j hji
    exact h _ ⟨i, hi, j, hji, rfl⟩
  · rintro h _ ⟨i, hi, j, hji, rfl⟩
    exact h i hi j hji

theorem lt_of_mem_free_conj_distinctPairs {m x : ℕ}
    (hx : x ∈ (NFO.conj (distinctPairs m)).free) : x < m := by
  obtain ⟨φ, hφ, hx⟩ := (NFO.free_conj _ x).1 hx
  simp only [distinctPairs, List.mem_flatMap, List.mem_map, List.mem_range] at hφ
  obtain ⟨i, hi, j, hji, rfl⟩ := hφ
  simp only [NFO.free, Finset.mem_insert, Finset.mem_singleton] at hx
  omega

/-- On the names $0, \dots, m-1$, `upds` reads the values of a list of length $m$. -/
private theorem upds_range {α : Type*} (ρ : ℕ → α) {m : ℕ} {v : List α} (hv : v.length = m) (i : ℕ)
    (hi : i < m) : NFO.upds ρ (List.range m) v i = v[i]'(by omega) := by
  have h := NFO.upds_getElem ρ (xs := List.range m) List.nodup_range (v := v) (by simp [hv]) i
    (by simpa using hi)
  rwa [List.getElem_range] at h

/-- The values given to the names $0, \dots, m-1$ are pairwise distinct iff the list of values
has no duplicates. -/
private theorem distinct_upds_range_iff {α : Type*} (ρ : ℕ → α) {m : ℕ} {v : List α}
    (hv : v.length = m) :
    (∀ i < m, ∀ j < i, NFO.upds ρ (List.range m) v j ≠ NFO.upds ρ (List.range m) v i) ↔
      v.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  constructor
  · intro h j i hj hi hji
    have := h i (by omega) j hji
    rwa [upds_range ρ hv j (by omega), upds_range ρ hv i (by omega)] at this
  · intro h i hi j hji
    rw [upds_range ρ hv j (by omega), upds_range ρ hv i hi]
    exact h j i _ _ hji

/-- **At least $m$ elements.** The sentence $\exists x_0 \dots \exists x_{m-1}$ saying that
$x_0, \dots, x_{m-1}$ are pairwise distinct. -/
def atLeast (m : ℕ) : NFO := NFO.exs (List.range m) (NFO.conj (distinctPairs m))

@[simp] theorem free_atLeast (m : ℕ) : (atLeast m).free = ∅ := by
  ext x
  simp only [atLeast, NFO.free_exs, List.mem_range, Finset.notMem_empty, iff_false, not_and]
  exact fun hx h => h (lt_of_mem_free_conj_distinctPairs hx)

theorem eval_atLeast {n : ℕ} (S : ℕ → List (Fin n) → Prop) (m : ℕ) (ρ : ℕ → Fin n) :
    NFO.Eval S (atLeast m) ρ ↔ m ≤ n := by
  rw [atLeast, NFO.eval_exs]
  simp only [List.length_range, eval_conj_distinctPairs]
  constructor
  · rintro ⟨v, hv, h⟩
    simpa [hv] using ((distinct_upds_range_iff ρ hv).1 h).length_le_card
  · intro hmn
    refine ⟨List.ofFn fun i : Fin m => Fin.castLE hmn i, by simp, ?_⟩
    exact (distinct_upds_range_iff ρ (by simp)).2
      (List.nodup_ofFn.2 (Fin.castLE_injective hmn))

/-- **Isomorphism type of a graph.** For a graph $G$ with $m$ vertices, the sentence saying that
there are $m$ distinct vertices $x_0, \dots, x_{m-1}$, every vertex is one of them, and for all
$a, b < m$ there is an edge from $x_a$ to $x_b$ (relation symbol $0$) exactly when $G$ has an edge
from $a$ to $b$. -/
def isoType (G : FaginGraph) : NFO :=
  NFO.exs (List.range G.1) (NFO.and (NFO.conj (distinctPairs G.1))
    (NFO.and (NFO.all G.1 (NFO.disj ((List.range G.1).map fun i => NFO.eq G.1 i)))
      (NFO.conj ((List.range G.1).flatMap fun a => (List.range G.1).map fun b =>
        bif G.2.getD (a * G.1 + b) false then NFO.rel 0 [a, b]
        else NFO.not (NFO.rel 0 [a, b])))))

@[simp] theorem free_isoType (G : FaginGraph) : (isoType G).free = ∅ := by
  ext x
  simp only [isoType, NFO.free_exs, List.mem_range, Finset.notMem_empty, iff_false, not_and]
  intro hx hlt
  apply hlt
  simp only [NFO.free, Finset.mem_union] at hx
  rcases hx with hx | hx | hx
  · exact lt_of_mem_free_conj_distinctPairs hx
  · simp only [NFO.all, NFO.free, Finset.mem_erase] at hx
    obtain ⟨hne, hx⟩ := hx
    obtain ⟨φ, hφ, hx⟩ := (NFO.free_disj _ x).1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
    simp only [NFO.free, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [List.mem_range] at hi
    omega
  · obtain ⟨φ, hφ, hx⟩ := (NFO.free_conj _ x).1 hx
    obtain ⟨a, ha, hφ⟩ := List.mem_flatMap.1 hφ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hφ
    simp only [List.mem_range] at ha hb
    revert hx
    cases G.2.getD (a * G.1 + b) false <;> intro hx <;> simp [NFO.free] at hx <;> omega

private theorem eval_cond_not {α : Type*} (S : ℕ → List α → Prop) (c : Bool) (φ : NFO)
    (ρ : ℕ → α) : NFO.Eval S (bif c then φ else NFO.not φ) ρ ↔ (NFO.Eval S φ ρ ↔ c = true) := by
  cases c <;> simp [NFO.Eval]

private theorem eval_isoType_iff (G G' : FaginGraph) (extra : ℕ → List (Fin G'.1) → Prop)
    (ρ : ℕ → Fin G'.1) :
    NFO.Eval (faginBase G' extra) (isoType G) ρ ↔ ∃ v : List (Fin G'.1), v.length = G.1 ∧
      v.Nodup ∧ (∀ c, c ∈ v) ∧ ∀ (a b : ℕ) (ha : a < v.length) (hb : b < v.length),
        (faginEdge G' v[a] v[b] ↔ G.2.getD (a * G.1 + b) false = true) := by
  rw [isoType, NFO.eval_exs]
  simp only [List.length_range]
  refine exists_congr fun v => and_congr_right fun hv => ?_
  have key := upds_range ρ hv
  simp only [NFO.Eval]
  rw [eval_conj_distinctPairs, distinct_upds_range_iff ρ hv]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · rw [NFO.eval_all]
    refine forall_congr' fun c => ?_
    rw [NFO.eval_disj]
    constructor
    · rintro ⟨_, hφ, h⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hφ
      rw [List.mem_range] at hi
      simp only [NFO.Eval, Function.update_self, Function.update_of_ne (Nat.ne_of_lt hi)] at h
      rw [h, key i hi]
      exact List.getElem_mem _
    · intro hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      refine ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩, ?_⟩
      simp only [NFO.Eval, Function.update_self,
        Function.update_of_ne (Nat.ne_of_lt (by omega : i < G.1))]
      rw [key i (by omega)]
  · rw [NFO.eval_conj]
    constructor
    · intro h a b ha hb
      have := h _ (List.mem_flatMap.2 ⟨a, List.mem_range.2 (by omega),
        List.mem_map.2 ⟨b, List.mem_range.2 (by omega), rfl⟩⟩)
      rw [eval_cond_not] at this
      simpa [NFO.Eval, faginBase, key a (by omega), key b (by omega)] using this
    · intro h φ hφ
      obtain ⟨a, ha, hφ⟩ := List.mem_flatMap.1 hφ
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hφ
      rw [List.mem_range] at ha hb
      rw [eval_cond_not]
      simpa [NFO.Eval, faginBase, key a ha, key b hb] using h a b (by omega) (by omega)

/-- **The isomorphism type of a graph defines its isomorphism class.** A graph $G'$, with any
interpretation of the extra relations and any assignment, satisfies the isomorphism-type sentence of
a graph $G$ if and only if $G$ and $G'$ are isomorphic. -/
theorem eval_isoType (G G' : FaginGraph) (extra : ℕ → List (Fin G'.1) → Prop) (ρ : ℕ → Fin G'.1) :
    NFO.Eval (faginBase G' extra) (isoType G) ρ ↔ faginIso G G' := by
  rw [eval_isoType_iff]
  constructor
  · rintro ⟨v, hv, hnd, hcov, hedge⟩
    have hle : G.1 ≤ G'.1 := by simpa [hv] using hnd.length_le_card
    have hge : G'.1 ≤ G.1 := by
      calc G'.1 = (Finset.univ : Finset (Fin G'.1)).card := by simp
        _ ≤ v.toFinset.card := Finset.card_le_card fun c _ => List.mem_toFinset.2 (hcov c)
        _ ≤ v.length := List.toFinset_card_le v
        _ = G.1 := hv
    let σf : Fin G.1 → Fin G'.1 := fun a => v[a.val]'(by omega)
    have hinj : Function.Injective σf := fun a b h => Fin.ext ((hnd.getElem_inj_iff).1 h)
    have hbij : Function.Bijective σf :=
      (Fintype.bijective_iff_injective_and_card σf).2 ⟨hinj, by simp; omega⟩
    exact ⟨by omega, Equiv.ofBijective σf hbij, fun a b =>
      (hedge a b (by omega) (by omega)).symm⟩
  · rintro ⟨hn, σ, hσ⟩
    refine ⟨List.ofFn fun a : Fin G.1 => σ a, by simp, List.nodup_ofFn.2 σ.injective,
      fun c => List.mem_ofFn.2 ⟨σ.symm c, by simp⟩, fun a b ha hb => ?_⟩
    rw [List.length_ofFn] at ha hb
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact (hσ ⟨a, ha⟩ ⟨b, hb⟩).symm

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
