# Rigid motions preserve pairwise distances

For real normed spaces `E` and `F`, every
linear isometry `Q : E →ₗᵢ[ℝ] F`, translation `t : F` and family of points `v : ι → E`, the
family `i ↦ Q (v i) + t` is congruent to `v`: all its pairwise distances are those of `v`. This
is Mathlib's `Congruent.comp_left` for the isometry `x ↦ Q x + t`.

## Sources

- I. P. Egorov, "Similarity", Encyclopedia of Mathematics, <https://encyclopediaofmath.org/index.php?title=Similarity&oldid=31636>, second paragraph (an isometric mapping is a similarity with coefficient one).
