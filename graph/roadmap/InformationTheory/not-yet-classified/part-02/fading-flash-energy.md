# Near-optimal noncoherent fading requires energy at unbounded amplitudes

For noise power $N>0$, the divergence in nats from an energy-$s$ Rayleigh fading output to
the zero-input output is $D(s)=s/N-\log(1+s/N)$. The supremum of $D(s)/s$ over $s>0$ is
$1/N$, and it is not attained at finite energy. For any finite list of nonnegative input
energies with positive total, the fraction of energy carried by entries at most $A>0$ is
at most $(1/N-\sum D(s_i)/\sum s_i)A/\log(1+A/N)$. Consequently that fraction must vanish
at every fixed cutoff as divergence per energy approaches its supremum.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §21.3, (21.11), pp. 416–417, gives the Rayleigh divergence per unit cost, its supremum, and the qualitative flash-signaling requirement. Starting from the divergence in nats, this formalization proves an explicit finite-list bound on the fraction of energy below or at each cutoff. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
