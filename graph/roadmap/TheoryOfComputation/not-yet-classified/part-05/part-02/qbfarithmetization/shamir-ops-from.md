# Shamir's operator sequence after outer variables

For the variables `outer` quantified
further out and a prefix $(e_1, v_1), \dots, (e_m, v_m)$, the sequence is
$Q_1 v_1, L_{\mathrm{outer}, v_1}, \mathrm{shamirOpsFrom}(\mathrm{outer} \mathbin{+\!+} [v_1],
[(e_2, v_2), \dots])$, where $Q_1$ is $\exists$ when $e_1$ is true and $\forall$ otherwise and
$L_{\mathrm{outer}, v_1}$ linearizes every variable of $\mathrm{outer} \mathbin{+\!+} [v_1]$; the
empty prefix gives the empty sequence.
