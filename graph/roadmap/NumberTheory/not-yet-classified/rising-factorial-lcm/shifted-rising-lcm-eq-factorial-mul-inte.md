# Shifted Rising LCM eq factorial mul interval LCM

Exact closed form for shifted lcms once every point of the covered interval is
either a block start or a block endpoint: `shiftedRisingLCM a r N =
(r - 1).factorial * intervalLCM a (a + N + r - 2)` for `a, r, N > 0` with
`r - 1 ≤ N`.
