# Random Sign Mutual Info

Mutual information in nats for the joint mass `p` of the sign and noisy word. It is the
sum over `(b,y)` of `p(b,y) log(p(b,y)/(p_B(b) p_Y(y)))`, where `p_B` and `p_Y` are the
marginals. An atom of mass zero contributes zero.
