/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// Browser embedding code from the ATLAS search prototype.
/**
 * Query embedding: the static lookup table, in the browser.
 *
 * model2vec's entire forward pass is four lines — tokenize, look up one row
 * per token, average, normalise — so this module has no model and no
 * runtime. It reads the quantised table (static/search-preview/table.bin)
 * the prototype's build wrote from the model.
 *
 * Pure: no I/O, no node: imports. The caller fetches the bytes and hands
 * them over, so the same code serves the static site and the single-file
 * distributable.
 */

import { tokenizeToIds } from "./wordpiece.mjs";

const MAGIC = "ATQ1";

/**
 * @typedef {object} Table
 * @property {Int8Array} rows      vocab*dim row-major int8 embeddings
 * @property {Float32Array} scales per-row dequantisation scale
 * @property {number} dim
 * @property {number} vocabSize
 * @property {Map<string, number>} vocab  piece -> row index
 * @property {string} modelId
 * @property {string} revision
 */

/**
 * Parse the quantised table.
 *
 * Separate from fetching so the caller owns caching and the loading state.
 *
 * @param {ArrayBuffer} buffer   contents of table.bin
 * @param {object} vocabJson     piece -> id, from vocab.json
 * @returns {Table}
 */
export function loadTable(buffer, vocabJson) {
  const bytes = new Uint8Array(buffer);
  const magic = String.fromCharCode(...bytes.subarray(0, 4));
  if (magic !== MAGIC) {
    throw new Error(`not a quantised table: magic ${JSON.stringify(magic)}`);
  }

  const view = new DataView(buffer);
  const headerLength = view.getUint32(4, true);
  const header = JSON.parse(
    new TextDecoder().decode(bytes.subarray(8, 8 + headerLength)),
  );
  if (header.kind !== "table" || header.scaling !== "per_row") {
    throw new Error(`unexpected table header: ${JSON.stringify(header)}`);
  }

  const { rows, dim } = header;
  const scalesAt = 8 + headerLength;
  const dataAt = scalesAt + rows * 4;
  if (dataAt + rows * dim > bytes.length) {
    throw new Error("table is truncated");
  }

  return {
    rows: new Int8Array(buffer, dataAt, rows * dim),
    // Copied rather than viewed: the float32 array needs 4-byte alignment and
    // the header length does not guarantee it.
    scales: new Float32Array(buffer.slice(scalesAt, scalesAt + rows * 4)),
    dim,
    vocabSize: rows,
    vocab: new Map(Object.entries(vocabJson)),
    modelId: header.model_id,
    revision: header.revision,
  };
}

/**
 * Mean-pool rows and L2-normalise, dequantising via the per-row scales.
 *
 * Separate from embedQuery so parity tests can drive it from a known id list
 * without going through tokenization.
 *
 * Returns null for an empty id list: normalising a zero vector divides by
 * zero, and gibberish queries reach here (unknown words are dropped, not
 * mapped to [UNK]).
 *
 * @param {number[]} ids
 * @param {Table} table
 * @returns {Float32Array | null}
 */
export function poolRows(ids, table) {
  if (!ids || ids.length === 0) return null;

  const { dim, rows, scales, vocabSize } = table;
  const total = new Float32Array(dim);

  for (const id of ids) {
    if (!Number.isInteger(id) || id < 0 || id >= vocabSize) continue;
    const base = id * dim;
    const scale = scales[id];
    for (let i = 0; i < dim; i += 1) total[i] += rows[base + i] * scale;
  }

  let norm = 0;
  for (let i = 0; i < dim; i += 1) norm += total[i] * total[i];
  if (norm === 0) return null;

  norm = Math.sqrt(norm);
  for (let i = 0; i < dim; i += 1) total[i] /= norm;
  return total;
}

/**
 * Embed a query string. Null when it produced no known tokens.
 *
 * @param {string} text
 * @param {Table} table
 * @returns {Float32Array | null}
 */
export function embedQuery(text, table) {
  return poolRows(tokenizeToIds(text, table.vocab), table);
}

/**
 * Read the document matrix the ETL wrote: L2-normalised float32, row-major,
 * in the chunk order recorded in `manifest.embedding.chunk_order`.
 *
 * Shaped for `core.js::scoreVectors`, which takes a flat matrix and a dim.
 *
 * @param {ArrayBuffer} buffer  contents of vectors.bin
 * @param {number} dim
 * @returns {{ matrix: Float32Array, dim: number, count: number }}
 */
export function loadVectors(buffer, dim) {
  const matrix = new Float32Array(buffer);
  if (matrix.length % dim !== 0) {
    throw new Error(`vector blob of ${matrix.length} floats is not a multiple of ${dim}`);
  }
  return { matrix, dim, count: matrix.length / dim };
}
