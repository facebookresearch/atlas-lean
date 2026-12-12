# Channel

For the one-qubit generalized amplitude-damping Kraus matrices $K_0,\ldots,K_3$
with $\gamma,\nu\in[0,1]$, the memoryless channel on $n$ qubits is

$$
\Phi_n(A)=\sum_{r:\operatorname{Fin}(n)\to\operatorname{Fin}(4)} T_r A T_r^\dagger,
\qquad T_r(i,j)=\prod_{k\in\operatorname{Fin}(n)} K_{r(k)}(i(k),j(k)).
$$

Here $A$ is a block matrix, $i,j:\operatorname{Fin}(n)\to\operatorname{Fin}(2)$ are output and
input basis words, and $T_r^\dagger$ is the adjoint of $T_r$. For $n=0$ there is one empty word
and one empty Kraus choice; the empty product is $1$, so $\Phi_0$ is the identity on $1\times1$
matrices.
