# Parser

The fixed-length frame parser for `l` payload bits and `r` CRC bits with feedback taps
`taps`. It starts idle. From idle, `start` opens a frame with count `0`, a zero register and an
empty body, and any other token is rejected. In an open frame, `start` rejects and opens a fresh
frame; a bit is appended to the body, shifted into the register and counted while the count is
below `l + r`, and is rejected (returning to idle) otherwise; `endTok` accepts the first `l`
body bits when the count is `l + r` and the register is zero, and rejects otherwise, returning
to idle in both cases. An unfinished frame emits no final output.
