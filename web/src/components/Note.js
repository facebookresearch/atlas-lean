/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';

// An aside to the text around it.
export default function Note({ children }) {
  return <div className="atlas-note" role="note">{children}</div>;
}
