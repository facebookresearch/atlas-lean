#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

"""Ancestor watches of `guarded_inventory_components` off Linux, with a fake kqueue.

The kqueue, the watch descriptors and the directory sizes and timestamps are fakes, so no real
watch is armed and no other process's write can change the outcome; real files exist only under a
temporary root, for path resolution. The optimizer also sees a non-Linux `sys.platform`, so on
Linux these tests also exercise the optimizer's non-Linux branch, through the same fakes.
"""

from __future__ import annotations

import errno
import os
import re
import sys
import tempfile
import types
import unittest
from contextlib import contextmanager
from pathlib import Path
from unittest import mock

import optimize_imports as optimizer

REAL_OS = os
RENAME, DELETE, ATTRIB, REVOKE = 0x20, 0x1, 0x8, 0x40
VNODE, ADD, CLEAR = -4, 0x1, 0x20


class Fs:
    """Device, inode and mode come from the real lstat; size and timestamps are frozen at the
    first look, so only a test changes them."""

    def __init__(self) -> None:
        self.table: dict[str, dict[str, int]] = {}

    def look(self, path) -> dict[str, int]:
        key = REAL_OS.fspath(path)
        if key not in self.table:
            info = REAL_OS.lstat(key)
            self.table[key] = {"st_dev": info.st_dev, "st_ino": info.st_ino, "st_mode": info.st_mode,
                               "st_size": info.st_size, "st_mtime_ns": 1, "st_ctime_ns": 1}
        return self.table[key]

    def touch(self, path) -> None:
        """Something unrelated creates or removes a file in the directory `path`."""
        entry = self.look(path)
        entry["st_mtime_ns"] += 1
        entry["st_ctime_ns"] += 1

    def replace(self, path) -> None:
        """Another node takes the place of the directory `path`."""
        self.look(path)["st_ino"] += 10**9


class Watches:
    """A fake kqueue with fake watch descriptors.

    `refuse` maps a path to the errno its open fails with; `arm_errno` makes arming fail;
    `events` maps a path to the notes its watch reports at the first poll, as far as its
    registration asked for them. `registered` keeps each armed registration. `on_open(path)`,
    `on_refuse(path)` and `on_arm(count)` run when a watch is opened, when an open fails, and
    when watches are armed (count 1 for the first arming).
    """

    def __init__(self, fs: Fs, kqueue: bool = True, kqueue_errno: int | None = None,
                 refuse: dict | None = None, arm_errno: int | None = None, events: dict | None = None,
                 on_open=None, on_refuse=None, on_arm=None) -> None:
        self.fs, self.kqueue, self.kqueue_errno, self.arm_errno = fs, kqueue, kqueue_errno, arm_errno
        self.refuse, self.events = refuse or {}, dict(events or {})
        self.on_open, self.on_refuse, self.on_arm = on_open, on_refuse, on_arm
        self.open_fds: dict[int, Path] = {}
        self.armed: list[set[Path]] = []
        self.registered: dict[int, types.SimpleNamespace] = {}
        self.next_fd = 10**6

    def select(self) -> types.SimpleNamespace:
        module = types.SimpleNamespace(
            KQ_NOTE_RENAME=RENAME, KQ_NOTE_DELETE=DELETE, KQ_NOTE_ATTRIB=ATTRIB, KQ_NOTE_REVOKE=REVOKE,
            KQ_FILTER_VNODE=VNODE, KQ_EV_ADD=ADD, KQ_EV_CLEAR=CLEAR, KQ_EV_ERROR=0x4000, KQ_EV_EOF=0x8000,
            kevent=lambda ident, filter=None, flags=None, fflags=None: types.SimpleNamespace(
                ident=ident, filter=filter, flags=flags, fflags=fflags))
        if self.kqueue:
            module.kqueue = self.queue
        return module

    def queue(self):
        if self.kqueue_errno is not None:
            raise OSError(self.kqueue_errno, REAL_OS.strerror(self.kqueue_errno))
        watches = self

        class Queue:
            """Reports only on its own registrations, as a kqueue does."""

            def __init__(self) -> None:
                self.registered: dict[int, types.SimpleNamespace] = {}

            def control(self, changes, count, timeout):
                if changes is not None:
                    if watches.arm_errno is not None:
                        raise OSError(watches.arm_errno, REAL_OS.strerror(watches.arm_errno))
                    watches.armed.append({watches.open_fds[change.ident] for change in changes})
                    self.registered.update((change.ident, change) for change in changes)
                    watches.registered.update((change.ident, change) for change in changes)
                    if watches.on_arm:
                        watches.on_arm(len(watches.armed))
                    return []
                ready = []
                for fd, change in self.registered.items():
                    path = watches.open_fds.get(fd)
                    if path in watches.events and watches.events[path] & change.fflags:
                        ready.append(types.SimpleNamespace(ident=fd, flags=0,
                                                           fflags=watches.events.pop(path) & change.fflags))
                return ready[:count]

            def close(self) -> None:
                pass

        return Queue()

    def os(self):
        watches = self

        class Os:
            def __getattr__(self, name):
                return getattr(REAL_OS, name)

            def open(self, path, flags, *args):
                path = Path(path)
                if path in watches.refuse:
                    if watches.on_refuse:
                        watches.on_refuse(path)
                    code = watches.refuse[path]
                    raise OSError(code, REAL_OS.strerror(code), REAL_OS.fspath(path))
                if watches.on_open:
                    watches.on_open(path)
                watches.next_fd += 1
                watches.open_fds[watches.next_fd] = path
                return watches.next_fd

            def fstat(self, fd):
                if fd in watches.open_fds:
                    entry = watches.fs.look(watches.open_fds[fd])
                    return types.SimpleNamespace(st_dev=entry["st_dev"], st_ino=entry["st_ino"],
                                                 st_mode=entry["st_mode"])
                return REAL_OS.fstat(fd)

            def close(self, fd):
                if fd in watches.open_fds:
                    del watches.open_fds[fd]
                    return None
                return REAL_OS.close(fd)

        return Os()


@contextmanager
def optimizer_input(test: AncestorWatchTests, path: Path):
    """Guard `path` instead of the test's own input."""
    original, test.input = test.input, path
    try:
        yield
    finally:
        test.input = original


class NonLinuxSys:
    """`sys` as the optimizer sees it on a platform without inotify."""

    platform = "darwin"

    def __getattr__(self, name):
        return getattr(sys, name)


@contextmanager
def faked(fs: Fs, watches: Watches):
    def lstat(path):
        return types.SimpleNamespace(**fs.look(path))

    with mock.patch.object(Path, "lstat", lstat), mock.patch.object(optimizer, "select", watches.select()), \
            mock.patch.object(optimizer, "os", watches.os()), mock.patch.object(optimizer, "sys", NonLinuxSys()):
        yield


class AncestorWatchTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name).resolve()
        self.home = root / "home"
        self.project = self.home / "project"
        self.input = self.project / "Input.lean"
        self.project.mkdir(parents=True)
        self.input.write_text("-- input\n")

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def guard(self, fs: Fs, watches: Watches, body=lambda: None, **roots) -> None:
        try:
            with faked(fs, watches), optimizer.guarded_inventory_components({self.input}, **roots):
                body()
        finally:
            self.assertEqual(watches.open_fds, {}, "every watch descriptor is closed")

    def changed(self, path: Path, suffix: str = "") -> str:
        return "^" + re.escape(f"Snapshot collection input path identity changed: {path}") + suffix

    def test_no_change_is_no_error(self) -> None:
        fs = Fs()
        watches = Watches(fs)
        self.guard(fs, watches)
        self.assertIn(self.home, watches.armed[0])
        self.assertEqual({(change.filter, change.flags, change.fflags) for change in watches.registered.values()},
                         {(VNODE, ADD | CLEAR, RENAME | DELETE | ATTRIB | REVOKE)})

    def test_an_unrelated_write_in_an_armed_ancestor_is_no_change(self) -> None:
        # A write in an ancestor between the record of its stamps and the arming of its watch.
        for arming in (1, 2):
            with self.subTest(arming=arming):
                fs = Fs()
                self.guard(fs, Watches(fs, on_arm=lambda count, arming=arming:
                                       count == arming and fs.touch(self.home)))

    def test_an_ancestor_replaced_before_its_watch_is_opened_is_a_change(self) -> None:
        fs = Fs()

        def on_open(path):
            if path == self.home:
                fs.replace(path)

        with self.assertRaisesRegex(ValueError, self.changed(self.home) + "$"):
            self.guard(fs, Watches(fs, on_open=on_open))

    def test_an_ancestor_replaced_before_its_watch_is_armed_is_a_change(self) -> None:
        fs = Fs()
        with self.assertRaisesRegex(ValueError, self.changed(self.home) + "$"):
            self.guard(fs, Watches(fs, on_arm=lambda count: count == 1 and fs.replace(self.home)))

    def test_without_watches_an_ancestor_change_after_the_baseline_is_a_change(self) -> None:
        # No kqueue, or kqueue() out of descriptors: nothing is armed, so the caller's strict
        # stamps catch the change.
        for name, options in (("no kqueue", {"kqueue": False}),
                              ("kqueue EMFILE", {"kqueue_errno": errno.EMFILE})):
            with self.subTest(name):
                fs = Fs()
                watches = Watches(fs, **options)
                with self.assertRaisesRegex(ValueError, self.changed(self.home) + "$"):
                    self.guard(fs, watches, body=lambda: fs.touch(self.home))
                self.assertEqual(watches.armed, [])

    def test_an_ancestor_whose_watch_fails_keeps_its_strict_stamps(self) -> None:
        for code in (errno.EACCES, errno.EPERM, errno.EMFILE):
            with self.subTest(errno.errorcode[code]):
                fs = Fs()
                watches = Watches(fs, refuse={self.home: code}, on_refuse=fs.touch)
                with self.assertRaisesRegex(ValueError, self.changed(self.home) + "$"):
                    self.guard(fs, watches)
                self.assertTrue(all(self.home not in armed for armed in watches.armed))

    def test_a_failed_arming_is_an_error(self) -> None:
        fs = Fs()
        watches = Watches(fs, arm_errno=errno.EINVAL)
        with self.assertRaises(OSError) as raised:
            self.guard(fs, watches)
        self.assertEqual(raised.exception.errno, errno.EINVAL)
        self.assertEqual(watches.armed, [])

    def test_a_move_or_change_an_armed_watch_reports_is_a_change(self) -> None:
        for name, note in (("rename", RENAME), ("delete", DELETE), ("attributes", ATTRIB),
                           ("revoke", REVOKE)):
            with self.subTest(name):
                fs = Fs()
                with self.assertRaisesRegex(ValueError, self.changed(self.home, r" \(ancestor moved or changed\)$")):
                    self.guard(fs, Watches(fs, events={self.home: note}))

    def test_a_symlink_in_the_path_is_never_watched_and_keeps_its_strict_stamps(self) -> None:
        link = self.home / "link"
        link.symlink_to("project", target_is_directory=True)
        linked = link / self.input.name
        for name, change in (("no change", False), ("replaced before arming", True)):
            with self.subTest(name):
                fs = Fs()
                watches = Watches(fs, on_arm=lambda count: change and count == 1 and fs.replace(link))
                with optimizer_input(self, linked):
                    if change:
                        with self.assertRaisesRegex(ValueError, self.changed(link) + "$"):
                            self.guard(fs, watches)
                    else:
                        self.guard(fs, watches)
                        # The canonical directory is watched by the second guard.
                        self.assertIn(self.project, watches.armed[-1])
                self.assertTrue(all(link not in armed for armed in watches.armed))

    def test_an_input_directory_keeps_its_strict_stamps_with_its_watch_armed(self) -> None:
        for name, window in (("before arming", True), ("while guarded", False)):
            with self.subTest(name):
                fs = Fs()
                watches = Watches(fs, on_arm=lambda count: window and count == 1 and fs.touch(self.project))
                with self.assertRaisesRegex(ValueError, self.changed(self.project) + "$"):
                    self.guard(fs, watches, body=lambda: window or fs.touch(self.project),
                               inventory_roots={self.project})
                self.assertIn(self.project, watches.armed[0])


if __name__ == "__main__":
    unittest.main()
