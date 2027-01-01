/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.GroundEnergy

/-!
# Compressing a 2-local Hamiltonian instance to its touched qubits

An instance of the 2-local Hamiltonian problem gives its number $n$ of qubits in binary, so $n$
can be exponentially larger than the instance, while only the at most $2m$ qubits named by its
$m$ terms matter. `compressInstance` relabels these touched qubits, in increasing order, as
$0, \dots, n' - 1$ and keeps every list of entries; it is a plain computable function on lists
and natural numbers. The relabeling sends a qubit $q$ to the number of touched qubits below $q$
(`qubitRank`), so it is strictly increasing on the touched qubits and keeps $i < j$.

When every term is valid on $n$ qubits:

* every compressed term is valid on $n'$ qubits (`localTermValid_compressInstance`);
* $n' \le 2m$ and $n' \le n$ (`compressInstance_fst_le_two_mul`, `compressInstance_fst_le`);
* the compressed Hamiltonian has the same ground energy (`groundEnergy_compressInstance`): up to
  a permutation of the computational basis, the Hamiltonian on $n$ qubits is the compressed
  Hamiltonian tensored with the identity on the untouched qubits.

With no terms the instance compresses to zero qubits and the ground energy is $0$
(`compressInstance_nil`, `groundEnergy_hamiltonian_nil`).

Sources: J. Kempe, A. Y. Kitaev and O. Regev, The complexity of the local Hamiltonian problem,
SIAM Journal on Computing 35 (2006), 1070-1097, Section 1; A. Y. Kitaev, A. H. Shen and
M. N. Vyalyi, Classical and Quantum Computation, American Mathematical Society, 2002,
Section 14.4.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker
open Matrix

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

/-- **Touched qubits.** The qubits named by a list of 2-local terms: both qubits $i$ and $j$ of
every term $(i, j, e)$, each listed once, in order of first occurrence. -/
def touchedQubits (terms : List LocalTerm) : List ℕ :=
  (terms.flatMap fun t => [t.1, t.2.1]).dedup

/-- **Rank of a qubit.** For a list $L$ of natural numbers and a natural number $k$, the number
of entries of $L$ smaller than $k$. -/
def qubitRank (L : List ℕ) (k : ℕ) : ℕ :=
  (L.filter (· < k)).length

/-- **Relabeled term.** The term $(i, j, e)$ with $i$ and $j$ replaced by their ranks in $L$ and
the same entry list $e$. -/
def compressTerm (L : List ℕ) (t : LocalTerm) : LocalTerm :=
  (qubitRank L t.1, qubitRank L t.2.1, t.2.2)

/-- **Compressed 2-local Hamiltonian instance.** For a list of 2-local terms, the pair of the
number $n'$ of touched qubits and the list of terms with every qubit replaced by its rank among
the touched qubits, which relabels the touched qubits in increasing order as $0, \dots, n' - 1$;
entry lists are unchanged. -/
def compressInstance (terms : List LocalTerm) : ℕ × List LocalTerm :=
  ((touchedQubits terms).length, terms.map (compressTerm (touchedQubits terms)))

/-- **Membership in the touched qubits.** -/
theorem mem_touchedQubits {terms : List LocalTerm} {a : ℕ} :
    a ∈ touchedQubits terms ↔ ∃ t ∈ terms, a = t.1 ∨ a = t.2.1 := by
  simp [touchedQubits]

/-- **The touched qubits are listed without repetition.** -/
theorem nodup_touchedQubits (terms : List LocalTerm) : (touchedQubits terms).Nodup :=
  List.nodup_dedup _

/-- **Ranks of entries are in range.** The rank of an entry of $L$ is less than the length of
$L$. -/
theorem qubitRank_lt_length {L : List ℕ} {a : ℕ} (ha : a ∈ L) : qubitRank L a < L.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩

/-- **Ranks are strictly increasing.** If $a$ is an entry of $L$ and $a < b$, the rank of $a$ in
$L$ is less than the rank of $b$. -/
theorem qubitRank_lt_qubitRank {L : List ℕ} {a b : ℕ} (ha : a ∈ L) (hab : a < b) :
    qubitRank L a < qubitRank L b := by
  have h : L.filter (· < a) = (L.filter (· < b)).filter (· < a) := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    by_cases hx : x < a
    · simp [hx, hx.trans hab]
    · simp [hx]
  unfold qubitRank
  rw [h]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨a, List.mem_filter.mpr ⟨ha, by simpa using hab⟩, by simp⟩

/-- **Ranks are injective on entries.** -/
theorem qubitRank_injOn {L : List ℕ} {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L)
    (h : qubitRank L a = qubitRank L b) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd h (qubitRank_lt_qubitRank ha hab).ne
  · rfl
  · exact absurd h (qubitRank_lt_qubitRank hb hab).ne'

-- A list without repetition of numbers below `n` has as many entries as qubits it names.
private theorem card_subtype_mem {n : ℕ} {L : List ℕ} (hL : L.Nodup) (hLn : ∀ a ∈ L, a < n) :
    Fintype.card {p : Fin n // p.val ∈ L} = L.length := by
  rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup hL]
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, List.mem_toFinset]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hx
    exact ⟨⟨x, hLn x hx⟩, hx, rfl⟩

-- The rank map from the qubits named by `L` onto `{0, …, |L| - 1}`.
private noncomputable def rankEquiv {n : ℕ} {L : List ℕ} (hL : L.Nodup) (hLn : ∀ a ∈ L, a < n) :
    {p : Fin n // p.val ∈ L} ≃ Fin L.length :=
  Equiv.ofBijective (fun p => ⟨qubitRank L p.val.val, qubitRank_lt_length p.property⟩) (by
    have hinj : Function.Injective
        (fun p : {p : Fin n // p.val ∈ L} => (⟨qubitRank L p.val.val,
          qubitRank_lt_length p.property⟩ : Fin L.length)) := by
      intro p q h
      exact Subtype.ext (Fin.ext (qubitRank_injOn p.property q.property (congrArg Fin.val h)))
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
    rw [card_subtype_mem hL hLn, Fintype.card_fin])

/-- **Relabeling to ranks is a basis permutation and an identity tensor factor.** Let $L$ be a
list without repetition of numbers below $n$, and let every term of a list name only qubits in
$L$. Up to a permutation of the computational basis on $n$ qubits, the Hamiltonian of the list
on $n$ qubits is the Hamiltonian on $|L|$ qubits of the terms relabeled by their ranks in $L$,
tensored with the identity on the qubits outside $L$. -/
theorem hamiltonian_eq_submatrix_compress {n : ℕ} {L : List ℕ} (hL : L.Nodup)
    (hLn : ∀ a ∈ L, a < n) (terms : List LocalTerm)
    (hterms : ∀ t ∈ terms, t.1 ∈ L ∧ t.2.1 ∈ L) :
    ∃ (σ : Fin L.length → Fin n) (hσ : Function.Injective σ),
      hamiltonian n terms = (hamiltonian L.length (terms.map (compressTerm L)) ⊗ₖ
        (1 : Matrix ({p : Fin n // p ∉ Finset.univ.image σ} → Fin 2) _ ℂ)).submatrix
          (supportEquiv σ hσ) (supportEquiv σ hσ) := by
  let e := rankEquiv hL hLn
  let σ : Fin L.length → Fin n := fun q => (e.symm q).val
  have hσ : Function.Injective σ := Subtype.val_injective.comp e.symm.injective
  refine ⟨σ, hσ, hamiltonian_eq_submatrix_kronecker_one σ hσ terms _ fun t ht => ?_⟩
  obtain ⟨hi, hj⟩ := hterms t ht
  refine ⟨e ⟨⟨t.1, hLn _ hi⟩, hi⟩, e ⟨⟨t.2.1, hLn _ hj⟩, hj⟩, ?_, ?_, rfl⟩
  · simp [σ]
  · simp [σ]

/-- **Relabeling to ranks preserves the ground energy.** Let $L$ be a list of distinct qubits
below $n$ that contains both qubits of every term. Then the Hamiltonian of the list on $n$ qubits
and the Hamiltonian on $|L|$ qubits of the list relabeled by the ranks of the qubits in $L$ have
the same ground energy. -/
theorem groundEnergy_hamiltonian_eq_compress {n : ℕ} {L : List ℕ} (hL : L.Nodup)
    (hLn : ∀ a ∈ L, a < n) (terms : List LocalTerm)
    (hterms : ∀ t ∈ terms, t.1 ∈ L ∧ t.2.1 ∈ L)
    (h₁ : (hamiltonian n terms).IsHermitian)
    (h₂ : (hamiltonian L.length (terms.map (compressTerm L))).IsHermitian) :
    groundEnergy (hamiltonian n terms) h₁ =
      groundEnergy (hamiltonian L.length (terms.map (compressTerm L))) h₂ := by
  obtain ⟨σ, hσ, h⟩ := hamiltonian_eq_submatrix_compress hL hLn terms hterms
  rw [groundEnergy_congr h h₁ (h ▸ h₁)]
  exact groundEnergy_submatrix_kronecker_one h₂ _ _

/-! ### The compressed instance -/

/-- **Compression keeps the number of terms.** -/
theorem compressInstance_snd_length (terms : List LocalTerm) :
    (compressInstance terms).2.length = terms.length := by
  simp [compressInstance]

/-- **At most two touched qubits per term.** A list of $m$ terms compresses to at most $2m$
qubits. -/
theorem compressInstance_fst_le_two_mul (terms : List LocalTerm) :
    (compressInstance terms).1 ≤ 2 * terms.length := by
  have hlen : (terms.flatMap fun t => [t.1, t.2.1]).length = 2 * terms.length := by
    induction terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]
      ring
  exact hlen ▸ (List.dedup_sublist _).length_le

-- The touched qubits of valid terms are below the number of qubits.
private theorem touchedQubits_lt {n : ℕ} {terms : List LocalTerm}
    (h : ∀ t ∈ terms, localTermValid n t) : ∀ a ∈ touchedQubits terms, a < n := by
  intro a ha
  obtain ⟨t, ht, rfl | rfl⟩ := mem_touchedQubits.mp ha
  · exact (h t ht).1.trans (h t ht).2.1
  · exact (h t ht).2.1

private theorem mem_touchedQubits_of_mem {terms : List LocalTerm} {t : LocalTerm}
    (ht : t ∈ terms) : t.1 ∈ touchedQubits terms ∧ t.2.1 ∈ touchedQubits terms :=
  ⟨mem_touchedQubits.mpr ⟨t, ht, Or.inl rfl⟩, mem_touchedQubits.mpr ⟨t, ht, Or.inr rfl⟩⟩

/-- **Compression does not add qubits.** If every term of a list is valid on $n$ qubits, the
list compresses to at most $n$ qubits. -/
theorem compressInstance_fst_le {n : ℕ} {terms : List LocalTerm}
    (h : ∀ t ∈ terms, localTermValid n t) : (compressInstance terms).1 ≤ n := by
  change (touchedQubits terms).length ≤ n
  rw [← List.toFinset_card_of_nodup (nodup_touchedQubits terms)]
  calc (touchedQubits terms).toFinset.card ≤ (Finset.range n).card := by
        refine Finset.card_le_card fun a ha => ?_
        exact Finset.mem_range.mpr (touchedQubits_lt h a (List.mem_toFinset.mp ha))
    _ = n := Finset.card_range n

/-- **Compression keeps terms valid.** If every term of a list is valid on $n$ qubits, every
compressed term is valid on the number $n'$ of touched qubits. -/
theorem localTermValid_compressInstance {n : ℕ} {terms : List LocalTerm}
    (h : ∀ t ∈ terms, localTermValid n t) :
    ∀ t ∈ (compressInstance terms).2, localTermValid (compressInstance terms).1 t := by
  intro t' ht'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
  obtain ⟨hij, -, hrest⟩ := h t ht
  obtain ⟨hi, hj⟩ := mem_touchedQubits_of_mem ht
  exact ⟨qubitRank_lt_qubitRank hi hij, qubitRank_lt_length hj, hrest⟩

/-- **Compression preserves the ground energy.** If every term of a list is valid on $n$
qubits, the Hamiltonian of the list on $n$ qubits and the Hamiltonian of the compressed list on
the number $n'$ of touched qubits have the same ground energy. -/
theorem groundEnergy_compressInstance {n : ℕ} {terms : List LocalTerm}
    (h : ∀ t ∈ terms, localTermValid n t) (h₁ : (hamiltonian n terms).IsHermitian)
    (h₂ : (hamiltonian (compressInstance terms).1 (compressInstance terms).2).IsHermitian) :
    groundEnergy (hamiltonian n terms) h₁ =
      groundEnergy (hamiltonian (compressInstance terms).1 (compressInstance terms).2) h₂ :=
  groundEnergy_hamiltonian_eq_compress (nodup_touchedQubits terms) (touchedQubits_lt h) terms
    (fun _ ht => mem_touchedQubits_of_mem ht) h₁ h₂

/-! ### No terms -/

/-- **The empty instance compresses to zero qubits.** -/
theorem compressInstance_nil : compressInstance [] = (0, []) := rfl

/-- **The Hamiltonian of no terms has ground energy zero.** -/
theorem groundEnergy_hamiltonian_nil {n : ℕ} (h : (hamiltonian n []).IsHermitian) :
    groundEnergy (hamiltonian n []) h = 0 :=
  groundEnergy_zero h

end Cslib.Complexity.Classes.QMA
