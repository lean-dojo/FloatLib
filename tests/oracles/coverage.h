/*
 * Copyright (c) 2026 FloatLib. All rights reserved.
 * Released under MIT license as described in the file LICENSE.
 * Coverage of the vector streams of the MPFR oracles.
 */

#ifndef FLOATLIB_COVERAGE_H
#define FLOATLIB_COVERAGE_H

#include <stddef.h>
#include <stdio.h>
#include <string.h>

/*
 * The producers emit every named case of every format in all six rounding
 * directions. So for one operation the count of vectors is the same, and not
 * zero, in each format and direction, and a stream that is empty, truncated or
 * without one of them does not pass.
 */
static const char *const coverage_directions[] = {
    "nearestEven",    "nearestAway",    "towardZero",
    "towardPositive", "towardNegative", "awayFromZero"};
enum { COVERAGE_DIRECTIONS = 6 };

/* The cell of one vector in an array indexed by operation, format, direction. */
static size_t coverage_cell(size_t operation, size_t formats, size_t format,
                            const char *direction) {
  size_t index = 0;
  while (index + 1 < COVERAGE_DIRECTIONS &&
         strcmp(direction, coverage_directions[index]) != 0) {
    ++index;
  }
  return (operation * formats + format) * COVERAGE_DIRECTIONS + index;
}

static int coverage_complete(const size_t *cells, size_t operations,
                             size_t formats) {
  const size_t width = formats * COVERAGE_DIRECTIONS;
  for (size_t operation = 0; operation < operations; ++operation) {
    const size_t *row = cells + operation * width;
    for (size_t index = 0; index < width; ++index) {
      if (row[index] == 0 || row[index] != row[0]) {
        fprintf(stderr,
                "incomplete MPFR vector stream: operation %zu, format %zu, %s "
                "has %zu vectors, and the first format and direction %zu\n",
                operation, index / COVERAGE_DIRECTIONS,
                coverage_directions[index % COVERAGE_DIRECTIONS], row[index],
                row[0]);
        return 0;
      }
    }
  }
  return 1;
}

#endif
