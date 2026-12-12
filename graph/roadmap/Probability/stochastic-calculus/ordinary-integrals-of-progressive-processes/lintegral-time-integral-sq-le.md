# Lower-integral bound for an ordinary time integral

Let $P$ be a measure and $H$ a real
process indexed by nonnegative time whose paths are continuous for every sample. For $t \ge 0$,

$$\int_\Omega \left|\int_0^t H_s(\omega)\,ds\right|^2 dP(\omega) \le
  t \int_\Omega \int_{(0,t]} |H_s(\omega)|^2\,ds\,dP(\omega).$$

Both sides are lower integrals of nonnegative functions, so no measurability in the sample variable
is required; the right side is $t$ times the input energy of $H$ up to $t$.
