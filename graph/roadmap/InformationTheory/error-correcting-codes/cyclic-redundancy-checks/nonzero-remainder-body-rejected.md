# Nonzero Remainder Body rejected

A body with nonzero CRC remainder is rejected, whatever its length:
the frame has no accepted `Translates` result for any output. Rejection
happens only at `endTok`, so `runOut` still contains the first `l` body
bits emitted before validation.
