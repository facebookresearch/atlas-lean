# Fact (e), at every place

Let $a, b \in \mathbb{Q}^\times$ and $s \in \mathbb{Q}$. Then
$s \in S_{a,b}$ if and only if $s \in S_{a,b}(\mathbb{R})$ and $s \in S_{a,b}(\mathbb{Q}_p)$ for
every prime $p$.

The proof applies the Hasse–Minkowski theorem (`Rat.exists_diagonal_eq_iff_forall_local`) to the
form $-a x_2^2 - b x_3^2 + ab x_4^2$ and the value $1 - s^2/4$
(`QuaternionAlgebra.mem_reducedTraceSet_iff_exists_ternary`).

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 6: "(e) is a special case of the Hasse-Minkowski local-global principle for representing rationals by quadratic forms."
