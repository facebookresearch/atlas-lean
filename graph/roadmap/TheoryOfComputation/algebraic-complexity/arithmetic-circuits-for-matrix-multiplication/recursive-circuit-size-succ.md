# One-step size recurrence

For every field $F$, natural numbers $q$ and $k$, and list of
$t$ rank-one trilinear terms on $q \times q$ matrix coordinates, the recursive circuit sizes
satisfy $C(k+1) = t\,C(k) + 6 t q^{2(k+1)}$: one level-$k$ copy per term, plus the encoder's
$4 t q^{2(k+1)}$ and the decoder's $2 t q^{2(k+1)}$ gates. The list need not decompose the matrix
multiplication tensor.
