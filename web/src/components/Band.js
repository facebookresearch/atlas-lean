/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Section from './Section';

// A full-width section. Bands alternate their backgrounds by themselves (custom.css).
export default function Band(props) {
  return <Section {...props} band />;
}
