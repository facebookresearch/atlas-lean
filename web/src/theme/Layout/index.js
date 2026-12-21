/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
import React from 'react';
import Layout from '@theme-original/Layout';
import { PageTitle } from '@site/src/components/PageTitle';

export default function LayoutWrapper(props) {
  return (
    <Layout {...props}>
      {props.title && <PageTitle page={props.title} />}
      {props.children}
    </Layout>
  );
}
