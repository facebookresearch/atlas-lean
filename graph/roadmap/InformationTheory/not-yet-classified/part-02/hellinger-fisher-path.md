# Integrated Fisher energy controls Hellinger distance along a smooth path

On a finite alphabet take a continuously differentiable real amplitude $u_i(t)$ per symbol,
with derivative $g_i$. Between real parameters $a\lt b$, the sum of squared changes of the
nonnegative square roots $|u_i|$ is at most $(b-a)\int_a^b\sum_i g_i(t)^2\,dt$. When
$p_i(t)=u_i(t)^2$ sums to one, this is the squared Hellinger distance between the endpoints,
with no factor one half, bounded by $(b-a)/4$ times integrated square-root Fisher information
$J(t)=4\sum_i g_i(t)^2$. The inequality itself needs no normalization or common support.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.5(b), (VI.5), p. 661. The exercise asks for a bound on squared Hellinger distance by the averaged Fisher information for a parametric family of laws. The finite-amplitude formulation, including signed amplitudes, unnormalized paths and zero coordinates, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
