/**
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the license found in the
 * LICENSE file in the root directory of this source tree.
 */
// GitHub-style pipe tables for react-markdown without remark-gfm: the graph pages write
// curricula as tables. Without GFM, each table parses as a paragraph whose text nodes hold
// the pipes and line breaks; this turns such a paragraph into mdast table nodes. Pipes inside
// inline maths or code stay where they are, since those are separate nodes.
const DELIMITER = /^\s*:?-{3,}:?\s*$/;

function splitOn(nodes, char, types = ['text']) {
  const parts = [[]];
  for (const node of nodes) {
    if (!types.includes(node.type)) {
      parts[parts.length - 1].push(node);
      continue;
    }
    node.value.split(char).forEach((piece, i) => {
      if (i > 0) parts.push([]);
      if (piece) parts[parts.length - 1].push({ type: 'text', value: piece });
    });
  }
  return parts;
}

function textOf(nodes) {
  return nodes.map((n) => (n.type === 'text' ? n.value : '\u0000')).join('');
}

function trimCell(nodes) {
  const cell = nodes.map((n) => ({ ...n }));
  if (cell[0]?.type === 'text') cell[0].value = cell[0].value.replace(/^\s+/, '');
  const last = cell[cell.length - 1];
  if (last?.type === 'text') last.value = last.value.replace(/\s+$/, '');
  return cell.filter((n) => n.type !== 'text' || n.value);
}

function cellsOf(line) {
  const cells = splitOn(line, '|');
  if (cells.length && !textOf(cells[0]).trim()) cells.shift();
  if (cells.length && !textOf(cells[cells.length - 1]).trim()) cells.pop();
  return cells.map(trimCell);
}

function toTable(paragraph) {
  const lines = splitOn(paragraph.children, '\n').filter((line) => textOf(line).trim());
  if (lines.length < 2 || !textOf(lines[0]).trimStart().startsWith('|')) return null;
  const delimiter = cellsOf(lines[1]);
  if (!delimiter.length || !delimiter.every((cell) => DELIMITER.test(textOf(cell)))) return null;
  const align = delimiter.map((cell) => {
    const t = textOf(cell).trim();
    if (t.startsWith(':') && t.endsWith(':')) return 'center';
    return t.endsWith(':') ? 'right' : t.startsWith(':') ? 'left' : null;
  });
  const row = (line) => {
    const cells = cellsOf(line);
    return {
      type: 'tableRow',
      children: align.map((_, i) => ({ type: 'tableCell', children: cells[i] || [] })),
    };
  };
  return { type: 'table', align, children: [row(lines[0]), ...lines.slice(2).map(row)] };
}

function walk(node) {
  if (!node.children) return;
  node.children = node.children.map((child) => (child.type === 'paragraph' && toTable(child)) || child);
  node.children.forEach(walk);
}

export default function remarkPipeTables() {
  return walk;
}
