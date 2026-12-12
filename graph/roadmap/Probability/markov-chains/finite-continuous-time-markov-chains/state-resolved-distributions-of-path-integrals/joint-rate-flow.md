# Joint Rate Flow

Multiply the row of joint CDFs by the rate matrix at $t_+=\max(t,0)$:

$$
(FQ)_k(t,x)=\sum_i F_i(t,x)Q_{ik}(t_+).
$$

This algebraic product is defined for every matrix-valued $Q$, without any hypothesis
relating it to $X$. It includes the diagonal summand $F_k(t,x)Q_{kk}(t_+)$.
