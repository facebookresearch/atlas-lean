# Fir Overflow eq false of range bounds

For any integer bounds `kmin` and `kmax` (including `kmin > kmax`), if at every tap both the
rounded product and the running sum before clamping at that tap lie in `[kmin, kmax]` (the
initial accumulator is not constrained), then no overflow is flagged; with zero taps the flag
is `false` even when `kmin > kmax`.
