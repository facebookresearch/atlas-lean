# Start In Body aborts and restarts

A `start` inside a body aborts the partial frame and restarts: a
partial body followed by a clean frame returns the bits already
emitted from the partial body, namely its first `l` bits, followed by
the clean payload. The partial frame is discarded as a frame, but the
bits it emitted before the restart are already in the output and are
not retracted.
