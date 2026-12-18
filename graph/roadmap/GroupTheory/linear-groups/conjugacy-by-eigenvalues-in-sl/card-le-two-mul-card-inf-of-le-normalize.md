# Normalizers of Cartan subgroups

If `F` is finite with more than `2` elements, `T` is a
Cartan subgroup of `GL₂(F)` and `G ≤ N(T)`, then `|G| ≤ 2 |G ∩ T|`. Conjugation by `g ∈ G` sends a
non-scalar `x ∈ T` to an element of `T` with the trace and determinant of `x`, of which there are
at most `2` (`card_le_two_of_isCartanSubalgebra`). And `g x g⁻¹ = g' x g'⁻¹` forces `g'⁻¹ g` to
commute with `x`, hence to lie in `T` (`exists_eq_smul_one_add_smul_of_commute`).
