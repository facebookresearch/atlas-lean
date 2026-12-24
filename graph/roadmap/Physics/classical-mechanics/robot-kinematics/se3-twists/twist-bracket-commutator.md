# The twist bracket is the matrix commutator

For an angular-first pair $\mathcal V=(\omega,v)$ of vectors in $\mathbb R^3$, write
$[\mathcal V]=\begin{bmatrix}[\omega]&v\\0&0\end{bmatrix}$ for its [twist matrix](se3.md),
where $[\omega]x=\omega\times x$ for all $x\in\mathbb R^3$. Given twists
$\mathcal V_1=(\omega_1,v_1)$ and $\mathcal V_2=(\omega_2,v_2)$, let $\mathcal B$
be the twist $(\omega_1\times\omega_2,\,\omega_1\times v_2+v_1\times\omega_2)$.
Then

$$
[\mathcal B]=[\mathcal V_1][\mathcal V_2]-[\mathcal V_2][\mathcal V_1].
$$
