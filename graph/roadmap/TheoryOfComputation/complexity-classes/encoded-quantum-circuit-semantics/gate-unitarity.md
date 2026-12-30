# Unitarity on the full register

Let $N$ be a number of qubits and let an encoded gate on qubits $i<j<N$ have
$4\times4$ entry matrix $U$ with $U^*U=I$. For each basis index $0\le s<2^N$,
write $s_k$ for its bit at position $k$, starting at $0$ for the least significant bit.
Define the $2^N\times2^N$ complex matrix $G$ by

$$
G_{s,t}=\begin{cases}
U_{(s_i,s_j),(t_i,t_j)} & \text{if }s_k=t_k\text{ for every }k<N\text{ other than }i,j,\\
0 & \text{otherwise}.
\end{cases}
$$

Then $G$ is unitary: $G^*G=GG^*=I_{2^N}$.
