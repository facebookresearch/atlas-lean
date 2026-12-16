# Raising the level by $z \mapsto dz$

For $d \neq 0$ and $Md \mid N$, a cusp form $g$ of
weight $k$ on $\Gamma_1(M)$ gives the cusp form
$g \mid_k \begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}$ of weight $k$ on $\Gamma_1(N)$, which is
$z \mapsto d^{k-1} g(dz)$ (`CuspForm.levelRaise_apply`):
Mathlib's `CuspForm.translate` by `ModularForm.heckeDiagMatrix d`, restricted to $\Gamma_1(N)$ by
`CuspForm.gamma1_le_conj`.
